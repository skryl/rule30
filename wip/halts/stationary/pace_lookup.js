const base=0x252594b6594b652d9652594b6594965259496525949652d94b6594b652d9652d94b65n;
const delay=0x252594b652d96525949652d94b6594b6594b65949652d94b65n;
const merge=0x949652594b6594b6594b652d94b65n, cue=0x94b652d94b65n;
const layout=(a,w,c)=>{
 let z=0x224890e5n | BigInt(a)<<20n, h=0, n=w.length, j=129+60*c+1264*n;
 for(const d of w){
  z=z<<274n|base|BigInt(d&1)<<195n|BigInt(d>>1)<<263n;
  for(let l=0;l<5;l++) z=z<<198n|delay;
  a=d>>a&1;h+=a;
 }
 z=z<<116n|merge;
 for(let l=0;l<76*n+10;l++) z=z<<48n|cue;
 let T=468+3648*n-60*c;
 return {z,j,T,h,t:3648*n+419+180*c-240*h};
};
const scan=(a,w,c)=>{
 let {z,j,T,h,t}=layout(a,w,c),hit=null;
 for(let k=0;k<T;k++){
  if((z>>BigInt(T-1-k)&1023n)==0xbcn){hit=k;break}
  z=z^(z>>1n|z>>2n);
 }
 if(hit!==(h>=c?t:null))throw Error(JSON.stringify({a,w,c,h,T,t,hit}));
 return {a,w,c,h,T,t,hit}
};
const Zero=0x949652d94b6594b652d94b65n;
const option=b=>Zero|BigInt(b)<<85n;
const lookup=(a,w,table)=>{
 let z=0x224890e5n|BigInt(a)<<20n,h=0,n=w.length;
 for(let u of w){
  z=z<<274n|base|BigInt(u&1)<<195n|BigInt(u>>1)<<263n;
  for(let k=0;k<2;k++)z=z<<198n|delay;
  a=(u>>a)&1;h+=a;
 }
 z=z<<116n|merge;
 let N=20*n+6;
 for(let m=N-1;m>=0;m--)z=z<<96n|option(m<=n?table[m]:0);
 let bottom=25-96*N, t=455+1920*n-96*h;
 for(let i=0;i<=t+13;i++){
  if(i<=t&&((z>>BigInt(-bottom-i)&1023n)===0xbcn)!==(i===t))throw Error('marker '+i+' target '+t);
  if(i===t+1&&Number(z>>BigInt(-bottom-i-10)&1n)!==table[h])throw Error('literal');
  if(i===t+13&&Number(z>>BigInt(-bottom-i-1)&3n)!==(table[h]?2:1))throw Error('gate');
  z=z^(z>>1n|z>>2n);
 }
 return {w,n,h,t,value:table[h]};
};
const edge=t=>0x6c3996>>(2*((11+t)%12))&3;
const prepare=T=>{
 let v = new Uint8Array(5*T);
 for(let i=0;i<v.length;i++) v[i]=1-(i&1);
 for(let t=T-1;t>=0;t--){
  let q=edge(t), x=q&1,y=q>>1;
  for(let i=0;i<v.length;i++) {
   let b=v[i]^(x|y);
   v[i]=b;y=x;x=b;
  }
 }
 let r=0n;
 for(let i=0;i<v.length;i++)r=r<<1n|BigInt(v[i]);
 return r
};
const check=(a,w,c)=>{
 let {z,T,h,t}=layout(a,w,c), m=BigInt(T)*5n;
 let z0=z<<m|prepare(T), r=z0;
 let hit=null;
 for(let k=0;k<=T;k++){
  if(hit===null && (r>>(m+BigInt(T-1-k))&1023n)==0xbcn)hit=k;
  if(h<c&&k<T&&(r>>m&3n)!=BigInt(edge(k)))throw Error('edge at '+k);
  if(k<T)r=r^(r>>1n|r>>2n);
 }
 let mod=1n<<m;
 if(h<c&&r%mod!==2n*((mod-1n)/3n)+(m%2n?1n:0n))throw Error('bad alternating');
 if(hit!==(h>=c?t:null))throw Error(JSON.stringify({a,w,c,h,T,t,hit}));
 return {a,w,c,h,T,t,hit,first256:(z0&((1n<<256n)-1n)).toString(16)}
};
