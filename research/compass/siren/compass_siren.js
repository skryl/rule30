// Run with node compass_siren.js. No external dependencies.
const flag = "0110"
const encode = w => [...w].map(b => b+"000").join("")
const compile = (p,q) => p.flatMap((w,i) => [i===q?flag:encode(w),flag,flag,""])
const step = (p,i,w) => w && w.slice(1)+(w[0]==="1"?p[i%p.length]:"")
function check(ok) { if (!ok) throw Error("check failed") }
const words = m => Array.from({length:2**(m+1)-1},(_,i)=>(i+1).toString(2).slice(1))
const tables = m => m ? tables(m-1).flatMap(p=>words(1).map(w=>p.concat(w))) : [[]]
let boards=0, pops=0, marks=0, flags=0
for(let m=1;m<=3;m++) for(let p of tables(m)) for(let q=0;q<m;q++) for(let w of words(2)){
  const a=compile(p,q)
  let v=encode(w), x=w, hit=false
  boards++
  for(let i=0;i<80;i++){
    check(v.includes("11")===hit)
    const entry=i%4===0 && !hit
    if(entry) check(v===encode(x))
    if(entry && i/4%m===q && x.startsWith("1")) { hit=true; marks++ }
    if(entry) x=step(p,i/4,x)
    if(v[0]==="1" && a[i%a.length]===flag) flags++
    if(!v) break
    v=step(a,i,v)
    if(entry && hit) check(v.endsWith(flag))
    pops++
  }
}
let tape=encode("1"), table=compile(["1","","",""],1)
for(let i=0;i<=20;i++){
  if(i===5) check(tape==="000"+flag)
  if(i===8 || i===12 || i===20) check(tape===flag.repeat((i-4)/4))
  tape=step(table,i,tape)
}
// Exact moving Rule 30 columns on seed 11 at sites 0,1, blank elsewhere.
// Pack time from the low end. Each column is a prefix XOR of its drive.
const T=32*2501+1, mask=(1n<<BigInt(T+1))-1n, cols=[]
let a=0n,b=0n
for(let j=1;j>=-72;j--){
  let c=BigInt(j>=0)|(((a|b)<<1n)&mask)
  for(let k=1;k<=T;k*=2) c^=(c<<BigInt(k))&mask
  cols[1-j]=c; b=a; a=c
}
const raw=(e,j)=>Number((cols[1-j]>>BigInt(32*e+1))&1n)
function tap(i){
  for(let j=-3;j>=-72;j--) if(raw(2**i,j)) return j
  throw Error("increase spatial range")
}
const body = w => [...w].reverse().reduce((n,b)=>8*n+4+2*Number(b),0)
const e=1+body(flag)
check(e===2485 && tap(2)===-16 && raw(1,-16)!==raw(e,-16))
for(let j=-15;j<=1;j++) check(raw(1,j)===raw(e,j))
for(let u of ["0","01"]){
  const j=tap(3*u.length+1)
  check(raw(1+body(u),j)!==raw(e,j))
}
function probe(w){
  const s=1+body(w), r=tap(4)
  for(let d=1;d<=16;d++){
    let clear=raw(s+d,-2)
    for(let j=-3;j>r;j--) clear=clear && !raw(s+d,j)
    if(clear) return [d,r,raw(s+d,r)]
  }
  throw Error("no clearance")
}
const probes=["","0000","1000",flag].map(probe)
check(JSON.stringify(probes)==="[[15,-25,1],[11,-25,1],[9,-25,1],[11,-25,0]]")
console.log({boards,pops,marks,flags,probes})