'use strict'
// Turn the 28 proved command lists into standard, importable route files.
// The game directory supplies its own compression library.
const fs = require('node:fs')
const path = require('node:path')
const assert = require('node:assert/strict')

function makeRoutes(root) {
  const lz = require(path.resolve(root,'libs/thirdparty/lz-string.min.js'))
  const source = fs.readFileSync(path.resolve(__dirname,'../Examples.lean'),'utf8')
  const result = new Map()
  for (const [,num,text] of source.matchAll(/def example(\d\d) : List Nat := \[([\d,\s]+)\]/g)) {
    const keys = text.split(',').map(Number)
    assert.equal(+num,result.size)
    let stream = ''
    for(let i=0;i<keys.length;){
      const k=keys[i++]
      if(0<=k && k<=3) {
        let n=1
        while(i<keys.length && keys[i]===k){n++;i++}
        stream+='URDL'[k]+(n>1?String(n):'')
      } else if (4<=k && k<=7) stream+='t'+'URDL'[k-4]+':'
      else if(k===9 || k===10) stream+=k===9?'I47:':'I49:'
      else throw Error('unexpected key '+k)
    }
    const route=lz.compressToBase64(stream)
    assert.equal(lz.decompressFromBase64(route),stream)
    const id=String(+num+1).padStart(2,'0')
    result.set(id,{name:'kengta0',hard:'',seed:123456,version:'Ver 1.3.2',route})
  }
  assert.equal(result.size,28)
  return result
}

function checkRoutes(root,folder,write=false) {
  const reps=makeRoutes(root)
  if(write) fs.mkdirSync(folder,{recursive:false})
  for (const [id,replay] of reps) {
    const file=path.join(folder,id+'.h5route')
    if(write) fs.writeFileSync(file,JSON.stringify(replay)+'\n',{flag:'wx'})
    assert.deepEqual(JSON.parse(fs.readFileSync(file,'utf8')),replay)
  }
  return reps
}
module.exports={checkRoutes}
if(require.main===module) {
  const [game,folder]=process.argv.slice(2)
  if(!game) throw Error('node routes.cjs GAME_DIRECTORY [NEW_OUTPUT_DIRECTORY]')
  const out=folder||path.resolve(__dirname,'../Routes')
  console.log('PASS',checkRoutes(game,out,!!folder).size,'route files match Examples.lean')
}
