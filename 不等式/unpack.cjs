const fs=require('node:fs'),path=require('node:path'),zlib=require('node:zlib'),assert=require('node:assert/strict')
const read=f=>fs.readFileSync(path.join(__dirname,f))
const html=read('../坑塔数学证明.html').toString('utf8')
const extract=id=>Buffer.from(html.split('id="'+id+'">')[1].split('</script>')[0],'base64')
assert(read('check.wasm').equals(extract('wasm')))
const delta=zlib.gunzipSync(extract('gzip'))
const n=delta.length/16
const restored=Buffer.alloc(delta.length)
for(let j=0;j<16;j++){
 let v=0
 for(let i=0;i<n;i++)restored[i*16+j]=(v^=delta[n*j+i])
}
assert(read('proof.bin').equals(restored))
console.log('Identical WASM and proof, '+n+' rows')
