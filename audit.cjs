'use strict'
const assert=require('node:assert/strict'), fs=require('node:fs'), path=require('node:path')
const root=path.resolve(process.argv[2]||path.join(__dirname,'../game/tower'))
const txt=name=>fs.readFileSync(path.join(__dirname,name),'utf8')
const obj=name=>JSON.parse(fs.readFileSync(path.join(root,'project',name+'.js'),'utf8').replace(/^[^=]*=/,''))
const floor=obj('floors/MT0'),g=floor.map.flat(), data=obj('data'),maps=obj('maps'),enemy=obj('enemys')
const eq=assert.deepEqual
const xy=i=>[i%13,Math.floor(i/13)].join(',')
const adj=i=>[i-13,i+13,...(i%13?[i-1]:[]),...(i%13<12?[i+1]:[])].filter(j=>j>=0&&j<169)
const num=i=>g[i]>=200?enemy[maps[g[i]].id]:null
const open=i=>g[i]<86&&g[i]!=1
const indices=g.map((v,i)=>i)
for(const f of ['verify.c','不等式/rules.h'])eq(txt(f).split('map[169]={')[1].split('};')[0].match(/\d+/g).map(Number),g)
eq(data.main.floorIds,['MT0']);eq(floor.ratio,1)
const hero=data.firstData.hero
eq([hero.hp,hero.atk,hero.def,hero.mdef,hero.loc.x,hero.loc.y],[200,10,10,0,6,12])
const vals=data.values
eq([vals.redGem,vals.blueGem,vals.greenGem,vals.hatred,vals.purify,vals.redPotion,vals.bluePotion,vals.greenPotion,vals.yellowPotion],[1,1,10,2,3,25,75,18,178])
const income={31:25,32:75,33:18,34:178}
const mask=(a,m)=>a.filter((_,i)=>BigInt(m)>>BigInt(i)&1n)
const walls=indices.filter(i=>g[i]==1), foes=indices.filter(i=>num(i)&&i!=7)
eq([walls.length,foes.length],[61,25])
const core=mask(foes,0x83b74)
eq(core,[24,34,49,52,58,74,79,81,85,134]);eq(mask(foes,0x100000),[137])
function flood(i,cleared=new Set()){
 let R=new Set([i])
 for(let p of R)for(let j of adj(p))if(open(j)||cleared.has(j))R.add(j)
 return [...R]
}
for(const [bits,extra] of [['0x1010002000008',70],['0x1010010000008',84]]){
 let w=mask(walls,bits);eq(w,[14,extra,106,123])
 let r=flood(162,new Set([...w,...core]))
 let qty=v=>r.filter(i=>g[i]==v).length
 eq([27,28,29,47,49].map(qty),[7,3,2,4,3])
 eq(200+r.reduce((a,i)=>a+(income[g[i]]||0),0),821)
 console.log('cut',w.join(','),'H=821 A=17 D=13 Q=2 P=4 B=3')
}
let roomIds={A:0,C:10,E:26,F:32,G:47,H:54,L:64,O:82,P:87,S:103,T:105,U:107,W:117,Y:164}
let entry={A:[2],C:[24],E:[28,52],F:[58],G:[34],H:[53],L:[76],O:[81],P:[74,85],S:[102],T:[104],U:[94,120],W:[104,131],Y:[151,166]}
let meet=indices.map(()=>[])
for(let [name,i] of Object.entries(roomIds)){
 let r=flood(i),b=indices.filter(j=>!open(j)&&adj(j).some(p=>r.includes(p)))
 eq(b.filter(num),entry[name])
 for(let j of b)meet[j].push(name)
}
eq(walls.map(i=>meet[i].join('')).filter(z=>z.length>1).sort(),['AE','AE','FG','LS','OU','TU','TW'])
eq(foes.map(i=>meet[i].join('')).filter(z=>z.length>1),['TW'])
console.log('14 rooms and shared entrances OK')
function damage(i,a,d,m,h) {
 let e=num(i),skills=[e.special].flat(),has=v=>skills.includes(v)
 let atk=has(10)?a:e.atk,def=has(10)?d:has(3)?Math.max(e.def,a-1):e.def
 if(def>=a)return Infinity
 let turns=Math.ceil(e.hp/(a-def)),hit=(has(2)?atk:Math.max(0,atk-d))*(has(4)?2:1)
 return Math.max(0,(turns-1+Number(has(1)))*hit+(has(9)?3*m:0)-m)+(has(17)?h:0)
}
for(let a of [19,20])for(let q=0;q<=3;q++)for(let v of [60,82,106]){
 let c=x=>Math.min(x,v),guard=c((a==19?48:40)+20*q),bat=c(a==19?42:34)
 let T={A:c(a==19?50:42),C:v,E:Math.min(78,guard),F:c(87),G:guard,H:c(90),L:c(a==19?87:86),O:c(82),P:bat,S:c(82),T:c(a==19?65:60)-bat,U:Math.min(85,guard),W:bat,Y:c(78)}
 for(let i of foes)if(meet[i].length){
   // Any nonempty subset of charged rooms that might be opened together.
   for(let u=1;u<1<<meet[i].length;u++){
    let rooms=meet[i].filter((_,j)=>u>>j&1),items=rooms.flatMap(x=>flood(roomIds[x]))
    let fee=rooms.reduce((sum,k)=>sum+T[k],0)
    assert(fee<=v)
    for(let A=10;A<=a-items.filter(j=>g[j]==27).length;A++)
    for(let D=10;D<=16-items.filter(j=>g[j]==28).length;D++)
    for(let Q=q;Q<=3;Q++)assert(damage(i,A,D,10*Q,0)>=fee,'fee '+i+' '+rooms)
   }
 }
}
console.log('All local combat charges OK')
for(let alt of [false,true]){
let replay=JSON.parse(txt(alt?'13-B.h5route':'13.h5route')),lz=require(path.join(root,'libs/thirdparty/lz-string.min.js'))
eq([replay.name,replay.version],[data.firstData.name,data.firstData.version])
let word=lz.decompressFromBase64(replay.route)
let tokens=word.match(/[UDLR]\d*|t[UDLR]:|I(?:47|49):/g)
eq(tokens.join(''),word)
let actions=tokens.flatMap(z=>/^[UDLR]/.test(z)?Array(Number(z.slice(1)||1)).fill(z[0]):[z])
const log=JSON.parse(txt(alt?'audit2.json':'audit.json')),delta={U:-13,D:13,L:-1,R:1}
let p=162,hp=200,a=10,d=10,m=0,h=0,inventory={47:0,49:0},direction='U',total=0,gain=200
let seen=new Set()
let snap=()=>[xy(p),hp,a,d,m,h,inventory[47],inventory[49]]
let rows=['指令,动作,格号,x,y,名称,生命变化,生命,攻,防,盾,仇恨,镐,炸弹']
eq(log[0],snap())
for(let [j,z] of actions.entries()){
 let t='',old=hp,i=p
 if(z[0]=='t')direction=z[1]
 else{
  if(z[0]!='I')direction=z
  i=p+delta[direction];assert(adj(p).includes(i))
  let v=seen.has(i)?0:g[i]
  if(z[0]=='I'){
   let item=Number(z.slice(1,-1));assert(inventory[item]-->0)
   if(item==47){eq(v,1);t='挖'}else{assert(num(i)&&!num(i).notBomb);t='炸'}
  }else if(v>=200){
   let cost=damage(i,a,d,m,h);hp-=cost;total+=cost;assert(hp>0)
   h=(v==221?Math.floor(h/2):h)+2;t='战'
  }else{
   assert(open(i)||seen.has(i)||v==90);p=i
   if(v==90){eq(i,6);eq(j,actions.length-1);assert(hp>12);t='通关'}
   else if(v){
    t='取'
    if(v==27)a++;if(v==28)d++;if(v==29)m+=10
    if(income[v]){hp+=income[v];gain+=income[v]}
    if(v in inventory)inventory[v]++
   }
  }
  if(t){seen.add(i);rows.push([j+1,t,i,xy(i),num(i)?.name||maps[v].id,hp-old,...snap().slice(1)].join(','))}
 }
 eq(log[j+1],snap())
}
eq(log.length,actions.length+1)
eq([p,gain,total,hp,a,d,m],[6,1071,1058,13,19,15,30])
console.log('Original replay checked against all',actions.length,'commands. 1071 - 1058 = 13')
if(process.argv.includes('--csv'))fs.writeFileSync(path.join(__dirname,alt?'路线B.csv':'路线.csv'),'\ufeff'+rows.join('\r\n'))

}
