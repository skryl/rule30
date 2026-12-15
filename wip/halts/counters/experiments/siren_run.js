()=>{
const words=(m)=>Array.from({length:2**(m+1)-1},(_,i)=>(i+1).toString(2).slice(1))
const enc=w=>[...w].map(b=>b+"000").join("")
const tag=(r,i,w)=>w.length?w.slice(1)+(w[0]==="1"?r[i%r.length]:""):w
const compile=(p,q)=>p.flatMap((r,i)=>[i===q?"0110":enc(r),"0110","0110",""])
const products=(a,n)=>n===1?a.map(x=>[x]):products(a,n-1).flatMap(u=>a.map(v=>[...u,v]))
let boards=0,pops=0,marks=0,flags=0
for(let m=1;m<=3;m++)for(let p of products(words(1),m))for(let q=0;q<m;q++)for(let w of words(2)){
 let g=compile(p,q),v=enc(w),x=w,hit=false;
 boards++;
 for(let i=0;i<80;i++){
  if(v.includes("11")!==hit)throw new Error("wrong onset")
  let entry=i%4===0&&!hit
  if(entry&&v!==enc(x))throw new Error("wrong premark data")
  if(entry&&i/4%m===q&&x.startsWith("1")){hit=true;marks++;}
  if(entry)x=tag(p,i/4,x)
  if(v[0]==="1"&&g[i%g.length]==="0110")flags++;
  if(!v)break;
  let y=tag(g,i,v)
  if(entry&&hit&&!y.endsWith("0110"))throw new Error("missing flag")
  v=y;pops++
 }
}
return {boards,pops,marks,flags}
}