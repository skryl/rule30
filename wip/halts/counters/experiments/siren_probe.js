()=>{
const words=(m)=>Array.from({length:2**(m+1)-1},(_,i)=>(i+1).toString(2).slice(1))
const body=w=>[...w].reverse().reduce((a,b)=>8*a+4+2*Number(b),0)
const W=72, ex=words(5),M=1+Math.max(...ex.map(body))+16
const T=32*M+1,f=eval(load("runBase"))("11",T,W)
const raw=(e,r)=>f(r,32*e+1)
const tap=(a)=>{let r=-3;while(r>=-W&&!raw(2**a,r))r--;if(r< -W)throw new Error("off band");return r}
const slot=tap(4)
let count=0,hi=0,lo=0
for(let w of ex){
 let e=body(w)+1
 let d=1
 for(;d<=16;d++){
  let ok=raw(e+d,-2)
  for(let j=-3;j>slot;j--)ok=ok&&!raw(e+d,j)
  if(ok)break;
 }
 if(d!==16-e%16)throw new Error("wrong interval "+w)
 let value=raw(e+d,slot)
 if(!value)lo++;else hi++;
 if((w[1]==="1")!==(!value))throw new Error("wrong bit "+w)
 count++
}
return {T,W,slot,count,hi,lo}
}