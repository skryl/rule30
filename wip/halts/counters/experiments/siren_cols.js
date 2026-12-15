(seed,depth,indices)=>{
 const out = {}
 const times=[...new Set(indices)].sort((a,b)=>a-b)
 for(let t of times)out[t]=[]
 const len=times[times.length-1]+1
 const N=32768
 let a=new Uint32Array(N),b=new Uint32Array(N),c=new Uint32Array(N)
 const initial=new Uint32Array(depth+seed.length)
 for(let j=0;j<seed.length;j++)initial[depth+j]=Number(seed[j])
 for(let k=0;k<len;k+=N*32){
  const width=Math.min(N,Math.ceil((len-k)/32))
  let ticks=times.filter(t=>k<=t&&t<k+width*32)
  a.fill(0);b.fill(0)
  for(let j=seed.length-1;j>=-depth;j--){
   let carry=initial[j+depth]
   for(let i=0;i<width;i++){
    let v=a[i]|b[i],x=(v<<1)|carry
    x^=x<<1;x^=x<<2;x^=x<<4;x^=x<<8;x^=x<<16
    c[i]=x;carry=(x^v)>>>31
   }
   initial[j+depth]=carry
   for(let t of ticks)out[t].push((c[(t-k)>>>5]>>>(t&31))&1)
   let temp=b;b=a;a=c;c=temp
  }
 }
 return (j,t)=>out[t][seed.length-1-j]
}