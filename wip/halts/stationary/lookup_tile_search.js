
const G=z=>z^(z>>1n|z>>2n);
const M=w=>(1n<<BigInt(w))-1n;
const tile=(s,p=0)=>{
 let x=0n,w=0,h=0;
 for(let b of s){
  let k=Number(b==='B'),l=k?10:14;
  x=x<<BigInt(l)|BigInt((k?[0x252,0x365]:[0xb65,0x1652])[h]);
  w+=l;h^=k;
 }
 let y=x|(0x224890e5n<<BigInt(w));
 for(let i=0;i<p;i++)y=G(y);
 return [y&M(w),w]
};
const edgeP=t=>0x6c3996>>(2*((11+t)%12))&3;
const test=(s,src=0xbc,dst=0xbc,d=36,samples=16)=>{
 let [x,w]=tile(s,11);
 for(let i=0;i<samples;i++){
  let h=BigInt((i===0?0:Math.floor(Math.random()*4294967296)));
  for(let k=32;k<2*d-w;k+=32)h=h<<32n|BigInt(Math.floor(Math.random()*4294967296));
  let z=x|(BigInt(src)|(h<<10n))<<BigInt(w);
  for(let j=0;j<d;j++){
   if((z&3n)!==BigInt(edgeP(11+j)))return [false,j];
   z=G(z);
  }
  if(Number(z&1023n)!==dst)return [false,d,Number(z&1023n)]
 }
 return [true];
};
const words=(a,b)=>a===0?['B'.repeat(b)]:b===0?['A'.repeat(a)]:[...words(a-1,b).map(s=>'A'+s),...words(a,b-1).map(s=>'B'+s)];


const opts=['BAABBBAA','BABABBAA','BBAABBAA'];
const probes=(s,s2,d=72,loss=null)=>{
 let [x,w]=tile(s,11),[y,v]=tile(s2,11),j=w+v;
 let Z=new Set([y | (x | (0xbcn<<BigInt(w)))<<BigInt(v)]);
 let events=[],peak=0,zs=0;let W=j+10;
 for(let t=0;t<d;t++){
   for(let a=24;a<=96;a+=24){
    let k=j-a-t;
    if(k<0||k+10>W)events.push(['invalid',a,t,k,W]);
    if([...Z].some(z=>Number(z>>BigInt(k)&1023n)===0xbc))events.push(['hit',a,t,k,W])
   }
   if([...Z].some(z=>Number(z>>BigInt(v)&3n)!==edgeP(11+t)))events.push(['clock',t]);
   let q=loss===null?j+10-Math.floor(w*(t+1)/d):W-1-Number(loss>>BigInt(t)&1n);
   let R=new Set,m=M(q);
   for(let z of Z){
    R.add(G(z)&m);
    if(q===W-1&&Number(z>>BigInt(W-1))===0)R.add(G(z|1n<<BigInt(W))&m);
   }
   Z=R;W=q;
   peak=Math.max(peak,Z.size);zs+=Z.size;
   if(Z.size>5000)return {halt:t,peak,zs};
 }
 return {events:events.slice(0,3),peak,zs,out:[...new Set([...Z].map(z=>Number(z>>BigInt(v)&1023n).toString(16)))].slice(0,5)}
};

const gate=(P,L)=>{
 let Z=P.map(s=>new Set([tile(s,11)[0]|0xbcn<<96n])),W=106;
 let arr=[];
 for(let d=0;d<72;d++){
  let F=[];
  for(let k=0;k<Math.min(96,W);k++){
   let q=k-96+d;
   let steady=P.map(s=>Number(tile(s,(11+d)%12)[0]>>BigInt(k)&1n)).join('');
   let hit=Z.map(T=>{let V=new Set([...T].map(z=>Number(z>>BigInt(k)&1n)));return V.size===1?[...V][0]:'?' }).join('');
   if(steady[0]===steady[1]&&hit[0]!==hit[1]&&!hit.includes('?'))F.push([q,steady+hit])
  }
  if(F.length)arr.push([d,F]);
  let w=W-1-Number(L>>BigInt(d)&1n);
  Z=Z.map(T=>{
   let R=new Set,m=M(w);
   for(let z of T){
    R.add(G(z)&m);
    if(w===W-1&&Number(z>>BigInt(W-1))===0)R.add(G(z|1n<<BigInt(W))&m);
   }
   return R;
  });
  W=w;
 }
 return arr
};

const timing=s=>{
 let [z,w]=tile(s,11);z|=0xbcn<<BigInt(w);
 let idx=[],i=w,H=11;
 for(let u of s){
  let a=u==='B'?10:14;i-=a;H=(H+(a===10?6:0))%12;idx.push([i,H,a,0]);
 }
 for(let t=0;t<90;t++){
  for(let row of idx){
   let [i,p]=row;
   if(row[3]===0&&Number((z>>BigInt(i))&3n)!==edgeP(t+p))row[3]=t;
  }
  z=G(z);
 }
 return idx.map(([i,p,a,d])=>[a,d]);
};
const packLoss=(s,T)=>{
 let loss=0n,t=0;
 for(let [a,e] of timing(s)){
  if(T)e=T.shift();
  let d=e-t;
  if(d>a||2*d<a)return null;
  loss|=M(a-d)<<BigInt(t+2*d-a);
  t=e;
 }
 return loss;
};
