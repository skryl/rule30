// A raw bit at site 149. Each [distance, op] pair sends it out and back.
// The default crop covers the program. Full mode builds the complete patch.
import {row} from "./engine.mjs";
import {boot, restore, reverse, sequence, stock} from "./compass_scanner.mjs";

const duration=n=>6940+2020*n;
const cache=new Map();
const timeline=(j,t)=>BigInt("0b"+reverse(sequence(t,i=>stock(j,i))));

function strip(t,r,w) {
  if(t===0)return w;
  return sequence(r,i=>stock(-1-i))+restore(w,t,timeline(-r,t),timeline(1-r,t));
}

function relay(k,op,w) {
  const m=Number("01".includes(op)), d=Number("1I".includes(op));
  const r=78+9*k, t=71+10*k;
  const head=sequence(r-2,i=>stock(-1-i)^Number(4<=i&&i<=6));
  const mid=Array.from({length:t+1},(_,i)=>stock(1-r,i)^m);
  const low=[d^m];
  for(let i=t-1;i>=0;i--)low.push(low[low.length-1]^(mid[i]|stock(2-r,i)));
  const header=head+mid[0]+low[low.length-1];
  const a=BigInt("0b"+low.join("")), b=BigInt("0b"+mid.reverse().join(""));
  return header+restore(boot(w),t+1,a,b);
}

function trip(n,op,w) {
  w=strip(820*n,940*n,relay(195+15*n,op,w));
  w="0"+restore(boot(w),671,timeline(-1,671)^((1n<<671n)-1n),timeline(0,671));
  w=strip(1050*n+1640,945*n+1880,w);
  w=strip(931,1252,w);
  return sequence(16,i=>+w[i]^((12487>>(15-i))&1))+w.slice(16);
}

function tape(slots,full) {
  const key=JSON.stringify(slots);
  if(!full&&cache.has(key))return cache.get(key);
  const t=slots.reduce((total,[n])=>total+duration(n),838);
  let w=full?sequence(24*t,d=>stock(-1-d-t,t)):"";
  for(let i=slots.length-1;i>=0;--i)w=trip(...slots[i],w);
  w=boot(w);
  if(full) {
    let cut=w.length;
    while(cut&&+w[cut-1]===stock(149-cut))--cut;
    return w.slice(0,cut);
  }
  if(cache.size>=8)cache.delete(cache.keys().next().value);
  cache.set(key,w);
  return w;
}

export function compassTripSeed(bit=1,slots=[[1,"I"]],right=0,full=false) {
  if((bit!==0&&bit!==1)||!Number.isSafeInteger(right)||right<0||!Array.isArray(slots)||
     !slots.every(s=>Array.isArray(s)&&s.length===2&&Number.isSafeInteger(s[0])&&s[0]>=0&&
       typeof s[1]==="string"&&/^[01SI]$/.test(s[1])))
    throw Error("Use a bit, [distance, command] pairs with 0, 1, S or I, and a nonnegative right word.");
  const w=tape(slots,full);
  return row(reverse(w)+bit+reverse(right.toString(2)),149-w.length,sequence(101,i=>stock(148-w.length-i)));
}
