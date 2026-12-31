'use strict'
// Usage: node witness.cjs <directory with original main.js> <proof repository>
const fs=require('node:fs'), p=require('node:path'), assert=require('node:assert/strict')
const game=p.resolve(process.argv[2]), dir=p.resolve(process.argv[3])
const lz=require(p.join(game,'libs/thirdparty/lz-string.min.js'))
function trace(alt){
 const rep=JSON.parse(fs.readFileSync(p.join(dir,alt?'13-B.h5route':'13.h5route'),'utf8'))
 const word=lz.decompressFromBase64(rep.route)
 const units=word.match(/[UDLR]\d*|t[UDLR]:|I(?:47|49):/g)
 assert.equal(units.join(''),word)
 return units.flatMap(k=>k[0]=='t'?[4+'URDL'.indexOf(k[1])]:k[0]=='I'?[k=='I47:'?9:10]:
      Array(Number(k.slice(1)||1)).fill('URDL'.indexOf(k[0])))
}
let lines=[]
for(let [flag,name] of [[0,'routeA'],[1,'routeB']]){
 const ks=trace(flag)
 lines.push('def '+name+' : List Nat := [')
 for(let i=0;i<ks.length;i+=32)lines.push('  '+ks.slice(i,i+32).join(',')+(i+32<ks.length?',':']'))
}
console.log(lines.join('\n'))