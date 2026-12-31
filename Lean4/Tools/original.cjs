'use strict'
// Local differential test for the supplied H5 game. Node 22+ and an isolated
// Chromium process are used only in this optional test, never in the Lean proof.
const fs = require('node:fs'), p = require('node:path'), assert = require('node:assert/strict')
const http = require('node:http'), cp = require('node:child_process'), os = require('node:os')
const {once} = require('node:events')
const {setTimeout:wait} = require('node:timers/promises')
const [game,build,edge] = process.argv.slice(2)
if (!edge) throw Error('node original.cjs GAME_DIRECTORY CLEAN_BUILD_DIRECTORY BROWSER_EXECUTABLE')
const root=fs.realpathSync(game), dir=fs.realpathSync(build), repo=p.resolve(__dirname,'../..')
function lean(name,...args) {
  return cp.execFileSync(process.env.LEAN||'lean',['--run',p.resolve(__dirname,'../'+name+'.lean'),...args],{
    cwd:dir,env:{...process.env,LEAN_PATH:dir},maxBuffer:4*1024*1024,encoding:'utf8',windowsHide:true
  }).trim().split(/\r?\n/)
}
const [map,...fees]=lean('Matrix').map(line=>line.split(',').map(Number))
const reps=require('./routes.cjs').checkRoutes(root,p.resolve(__dirname,'../Routes'))
const ids=['A','B',...Array.from(reps.keys(),k=>String(+k))]
const model=Object.fromEntries(ids.map(k=>[k,[]]))
for(const row of lean('Trace','examples')){
  const [id,i,loc,...stats]=row.split(',')
  assert.equal(model[id].length,+i)
  model[id].push([loc%13+','+Math.floor(loc/13),...stats.map(Number)])
}
const load=name=>JSON.parse(fs.readFileSync(p.join(root,'project',name+'.js'),'utf8').replace(/^[^=]*=/,''))
const data=load('data'),floor=load('floors/MT0'),g=floor.map.flat()
const maps=load('maps'),foes=load('enemys')
assert.deepEqual(map,g)
assert.equal(data.firstData.version,'Ver 1.3.2')
assert.equal(data.firstData.name,'kengta0')
assert.deepEqual(data.main.floorIds,['MT0'])
assert.deepEqual(data.firstData.hero.items,{constants:{},tools:{},equips:{}})
assert.deepEqual(data.firstData.hero.flags,{})
const hero=data.firstData.hero
assert.deepEqual([hero.hp,hero.atk,hero.def,hero.mdef,hero.loc],[200,10,10,0,{x:6,y:12,direction:'up'}])
assert.equal(data.flags.enableNegativeDamage,false)
assert.equal(data.flags.enableGentleClick,true)
assert.equal(data.flags.enableMoveDirectly,true)
assert.equal(ids.reduce((n,id)=>n+model[id].length,0),9800)
assert.deepEqual(Object.keys(floor.events),['6,0'])
assert.deepEqual(floor.events['6,0'].slice(1),[
  {type:'setValue',name:'status:hp',operator:'-=',value:'12'},
  {type:'setValue',name:'status:hp',operator:'+=',value:'12'},{type:'win',reason:''}])
for(const k of ['afterBattle','afterGetItem','afterOpenDoor','cannotMove','cannotMoveIn','changeFloor','autoEvent'])
  assert.deepEqual(floor[k],{})
for(const t of g.filter(x=>x>=200)){
  const e=foes[maps[t].id]
  assert.equal(e.money,0)
  assert.equal(e.exp,0)
  assert.equal(!!e.notBomb,t==229||t==245)
}
const commands=cp.execFileSync(process.execPath,[p.resolve(__dirname,'witness.cjs'),root,repo],
  {encoding:'utf8',windowsHide:true}).replaceAll('\r','').trim()
assert.ok(fs.readFileSync(p.resolve(__dirname,'../Witness.lean'),'utf8').replaceAll('\r','').includes(commands))
console.log('PASS MT0 / 169 cells, 26 enemies, exit event, two original command lists and 28 generated recordings')
const server = http.createServer((req,res)=>{
  try {
    const part=decodeURIComponent(new URL(req.url,'http://127.0.0.1/').pathname)
    const f=fs.realpathSync(p.resolve(root,'.'+part))
    if(!f.startsWith(root+p.sep)||!fs.statSync(f).isFile())throw Error('outside root')
    const mime={'.js':'application/javascript','.css':'text/css','.html':'text/html','.png':'image/png',
      '.mp3':'audio/mpeg','.jpg':'image/jpeg','.json':'application/json'}
    res.setHeader('Content-Type', mime[p.extname(f)]||'application/octet-stream')
    fs.createReadStream(f).pipe(res)
  }catch{res.writeHead(404);res.end()}
})
async function until(test,msg){
  for(let i=0;i<500;i++){ const result=await test();if(result)return result;await wait(100) }
  throw Error('timeout: '+msg)
}
async function main(){
  server.listen(0,'127.0.0.1')
  await once(server,'listening')
  const path=fs.mkdtempSync(p.join(os.tmpdir(),'kengta-test-'))
  const proc=cp.spawn(edge,['--headless=new','--host-resolver-rules=MAP * ~NOTFOUND, EXCLUDE 127.0.0.1','--no-first-run','--no-default-browser-check',
    '--disable-background-networking','--mute-audio','--disable-sync','--user-data-dir='+path,
    '--remote-debugging-port=0','about:blank'],{windowsHide:true,stdio:'ignore'})
  let ws
  try{
    const cfg=p.join(path,'DevToolsActivePort')
    await until(()=>fs.existsSync(cfg),'launch')
    const port=fs.readFileSync(cfg,'utf8').split('\n')[0].trim()
    const tabs=await fetch('http://127.0.0.1:'+port+'/json/list').then(r=>r.json())
    ws=new WebSocket(tabs.find(t=>t.type==='page').webSocketDebuggerUrl)
    await new Promise((resolve,reject)=>{ws.onopen=resolve;ws.onerror=reject})
    const tasks=new Map()
    let id=0
    ws.onmessage=evt=>{
      const v=JSON.parse(evt.data)
      if(tasks.has(v.id)){ const h=tasks.get(v.id);tasks.delete(v.id);h(v) }
    }
    function call(method,params={}){
      return new Promise((resolve,reject)=>{
        let n=++id
        const timer=setTimeout(()=>{tasks.delete(n);reject(Error('timeout: '+method))},60000)
        tasks.set(n,v=>{clearTimeout(timer);if(v.error)reject(Error(v.error.message));else resolve(v.result)})
        ws.send(JSON.stringify({id:n,method,params}))
      })
    }
    async function js(expression){
      const x=await call('Runtime.evaluate',{expression,returnByValue:true})
      if(x.exceptionDetails)throw Error(x.exceptionDetails.exception?.description || x.exceptionDetails.text)
      return x.result.value
    }
    await call('Network.enable')
    const base='http://127.0.0.1:'+server.address().port
    await call('Network.setBlockedURLs',{urls:['https://*','http://www.*','http://h5mota.*','*games/upload*','*games/score*']})
    async function fresh(id){
      await call('Page.navigate',{url:base+'/index.html?test='+id})
      await wait(500)
      await until(()=>js("typeof core!='undefined' && !!core.firstData && !!core.startGame && document.getElementById('startButtonGroup').style.display!='none'"),'game start')
      await wait(500)
      await js("document.getElementById('startImageBackgroundDiv').click()")
    }
    const route=id=> id!=='A' && id!=='B' ? reps.get(id.padStart(2,'0')) : JSON.parse(fs.readFileSync(p.join(repo,id=='A'?'13.h5route':'13-B.h5route'),'utf8'))
    await fresh('matrix')
    await js(`var z=${JSON.stringify(route('A'))};core.startGame(z.hard,z.seed,core.decodeRoute(z.route));void 0`)
    await until(()=>js("core.status.floorId==='MT0'&&core.status.hero.hp==200&&core.status.replay.replaying"),'matrix start')
    await wait(600)
    let calls=0
    for(const [t,...expected] of fees){
      const positions=g.flatMap((x,i)=>x===t?[i]:[])
      assert.equal(expected.length,11*7*4*53)
      for(const i of positions) {
        const value=await js(`(()=>{
          let x=${i%13},y=${Math.floor(i/13)},id=core.getBlockId(x,y),out=[]
          if(id!==${JSON.stringify(maps[t].id)})throw Error(String(id))
          for(let a=10;a<=20;a++)for(let d=10;d<=16;d++)for(let j=0;j<4;j++)for(let h=0;h<=52;h++){
            core.setFlag('hatred',h)
            let info=core.getDamageInfo(id,{hp:1096,atk:a,def:d,mdef:j*10},x,y,'MT0')
            out.push(info==null?-1:info.damage)
          }
          return out
        })()`)
        assert.equal(value.length,expected.length)
        for(let j=0;j<value.length;j++)assert.equal(value[j],expected[j],'tile '+i+' tuple '+j)
        calls+=value.length
      }
    }
    assert.equal(calls,26*11*7*4*53)
    console.log('PASS',calls,'original getDamageInfo evaluations vs Lean (including blocked attacks)')
    let stateCount=0
    for(const id of ids){
      await fresh(id)
      const rep=route(id)
      await js(`window.log=[]
        window.snap=()=>{const h=core.status.hero;log.push([h.loc.x+','+h.loc.y,h.hp,h.atk,h.def,h.mdef,
          core.getFlag('hatred',0),core.itemCount('pickaxe'),core.itemCount('bomb')])}
        const act=core.control._doReplayAction,win=core.events.win
        core.control._doReplayAction=function(k){snap();return act.call(this,k)}
        core.events.win=function(...xs){snap();return win.apply(this,xs)}
        const rep=${JSON.stringify(rep)}
        core.startGame(rep.hard,rep.seed,core.decodeRoute(rep.route));core.status.replay.speed=24;void 0`)
      await wait(950)
      await js('core.resumeReplay();void 0')
      await until(()=>js("core.status.gameOver || core.status.replay.failed || !core.status.replay.replaying"),'playback')
      await wait(800)
      const result=await js(`(()=>{let r=core.status.replay
        return {log,failed:!!r.failed,remaining:r.toReplay.length,hp:core.status.hero.hp,over:!!core.status.gameOver}
      })()`)
      const saved=id==='A' || id==='B' ? JSON.parse(fs.readFileSync(p.join(repo,id=='A'?'audit.json':'audit2.json'),'utf8')) : null
      assert.deepEqual([result.failed,result.remaining,result.hp,result.over],[false,0,13,true])
      assert.equal(result.log.length,model[id].length)
      for(let i=0;i<result.log.length;i++){
        assert.deepEqual(result.log[i],model[id][i],id+' step '+i)
        if(saved)assert.deepEqual(result.log[i],saved[i],id+' recorded step '+i)
      }
      stateCount+=result.log.length
      console.log('PASS replay '+id, result.log.length-1, 'commands,',result.log.length,'states, HP 13')
    }
    assert.equal(stateCount,9800)
    console.log('PASS all original-engine comparisons,',ids.length,'replays,',stateCount,'states')
    await call('Browser.close')
  }finally{
    if(ws)ws.close()
    if(proc.exitCode===null)await Promise.race([once(proc,'exit'),wait(2000)])
    if(proc.exitCode===null)proc.kill()
    if(p.dirname(path)===p.resolve(os.tmpdir())&&p.basename(path).startsWith('kengta-test-')){
      try{fs.rmSync(path,{recursive:true,force:true,maxRetries:3})}catch{console.warn('Test profile in use:',path)}
    }
  }
}
main().catch(e=>{console.error(e);process.exitCode=1}).finally(()=>{server.close();server.closeAllConnections()})
