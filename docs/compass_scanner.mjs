// Compute a finite window of the fixed initial row. The next input
// word always starts at site 202. Use only through tick 2634*rounds.
import {scannerWindow} from "./scanner-inputs.mjs";
import {row} from "./engine.mjs";

const word = 863665196630573900275863889223n;
const stock = (j,t=0) => Number((word>>BigInt(((95+j+11*t)%101+101)%101))&1n);
const sequence = (n,f) => Array.from({length:n},(_,i)=>f(i)).join("");
const reverse = s => [...s].reverse().join("");

function inverse(target,n,j,phase=0,toggle=0) {
  const timeline = k => BigInt("0b"+reverse(sequence(n,t=>stock(k,phase+t))));
  const mask = (1n<<BigInt(n))-1n;
  return restore(target,n,timeline(j)^(toggle?mask:0n),timeline(j+1));
}

function restore(target,n,a,b) {
  const mask=(1n<<BigInt(n))-1n, last=BigInt(n-1);
  let out="";
  for(const bit of target) {
    let v=a|b;
    for(let k=1n;k<n;k<<=1n)v^=v<<k;
    const u=BigInt(bit)^((v>>last)&1n);
    out+=u?"1":"0";
    b=a; a=((v<<1n)^-u)&mask;
  }
  return out;
}

function arm(raw) {
  const n=raw.length;
  let x=Uint8Array.from(raw,Number);
  function place(bits) {
    x.copyWithin(bits.length,0);
    x.set(Uint8Array.from(bits,Number));
  }
  function shift(a,b) {
    for(let i=0;i<n;i++) {
      const u=x[i]^(a|b);
      x[i]=a;
      b=a; a=u;
    }
  }
  for(const op of reverse("YXX00X0X10aaa1X0Y1011")) {
    if(op==="X"||op==="Y") place(op==="X"?"0":"1");
    else shift(Number(op==="1"),Number(op==="a"));
  }
  for(let i=15;i>=0;i--)shift((52437>>i)&1,(13090>>i)&1);
  place("011001010000");
  return x.join("");
}

const marker=sequence(197,i=>stock(i))+"10001";
const platform="11110000"+sequence(930,i=>stock(-1-i,57));
const head=sequence(657,i=>stock(-1-i))+String(1-stock(-658));
const trace=(j,d)=>BigInt("0b1"+"00"+reverse(sequence(950,t=>d^stock(j,t))));
const right=trace(-658,1), far=trace(-657,0);
// Cache the first thirteen blocks of the fixed left background.
let prepared=scannerWindow;
function boot(w) {
  return arm(platform+inverse(w,808,-930,57)+"0".repeat(49));
}
function extend(w) {
  const reset="010"+restore(boot(w),5,10n,21n);
  return head+restore(boot(reset).slice(1),953,right,far);
}

export function compassScannerSeed(value=0,rounds=2) {
  if(!Number.isSafeInteger(rounds)||rounds<1||!Number.isSafeInteger(value)||value<0)
    throw Error("Use a nonnegative input and a positive round count.");
  const n=2634*(rounds+1);
  while(prepared.length<n)prepared=extend(prepared);
  return row(reverse(prepared.slice(0,n))+marker+reverse(value.toString(2)),-n);
}

// A short constant for the exact right-word recurrence.
export function scannerControl() {
  if(!prepared)prepared=extend("");
  return BigInt("0b"+prepared.slice(0,2634));
}

// The four write commands share the same counter and two inverse steps.
export {boot, marker, restore, reverse, sequence, stock};
