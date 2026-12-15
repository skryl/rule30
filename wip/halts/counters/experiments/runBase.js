(seed,T,D)=>{
 let a=0n,b=0n;
 const m=(1n<<BigInt(T+1))-1n
 const cols=new Map()
 for(let j=seed.length-1;j>=-D;j--){
  let v=BigInt(seed[j]||'0')|((a|b)<<1n)&m;
  for(let r=1;r<=T;r*=2)v^=(v<<BigInt(r))&m;
  cols.set(j,v)
  b=a;a=v
 }
 return (r,t)=>Number(cols.get(r)>>BigInt(t)&1n)
}