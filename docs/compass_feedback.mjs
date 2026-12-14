// A delayed XOR chooses between signals traveling in opposite directions.
// Coordinates here match Port.initialRow. For Port.compiled add 44 to start.
import {row} from "./engine.mjs";
import {compassSeed} from "./compass.mjs";

const word = 863665196630573900275863889223n;
export const stock = (j,t=0) => Number((word>>BigInt(((95+j+11*t)%101+101)%101))&1n);
const sequence = (n,f) => Array.from({length:n},(_,i)=>f(i)).join("");
const reverse = s => [...s].reverse().join("");

export function inverse(target,n,j,phase=0,toggle=0) {
  const timeline = k => BigInt("0b"+reverse(sequence(n,t=>stock(k,phase+t))));
  const mask = (1n<<BigInt(n))-1n, last=BigInt(n-1);
  let a=timeline(j)^(toggle?mask:0n), b=timeline(j+1), out="";
  for(const bit of target) {
    let v=a|b;
    for(let k=1n;k<n;k<<=1n)v^=v<<k;
    const u=BigInt(bit)^((v>>last)&1n);
    out+=u?"1":"0";
    b=a; a=((v<<1n)^-u)&mask;
  }
  return out;
}

export function arm(raw) {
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

const cache = new Map();
function control(d,q,commands) {
  const key = [d,q,commands].join("/");
  if(cache.has(key))return cache.get(key);
  const start=2020*q+671;
  const src=compassSeed(commands,0);
  const target=reverse(src.data.slice(0,-src.start));
  // The stock is recovered going back one tick with a 24-site margin.
  const n=target.length+24*(start+838);
  const tail=sequence(101,i=>stock(-1-target.length-i));
  const future=target+tail.repeat(Math.ceil(n/101)).slice(0,n-target.length);
  const bus="11110000"+sequence(930,i=>stock(-1-i,57))+inverse(future,808,-930,57);
  const raw=String(1-d)+inverse(arm(bus),start,-1,0,d);
  const bg=sequence(101,i=>stock(43-i));
  let cut=raw.length;
  while(cut&&raw[cut-1]===bg[(cut-1)%101])cut--;
  const prefix=reverse(raw.slice(0,cut));
  if(cache.size>=16)cache.clear();
  cache.set(key,prefix);
  return prefix;
}

// At L=2020*q+670, sites L-1,L,L+1 hold d,0,Number(c>9*q+3).
// At tick L+1, site L controls the new counter. It begins at L+839
// with base L-149. Advance its clock by 820 and base by -120 each round.
export function compassFeedbackSeed(d=1,q=0,c=3,commands="00101") {
  if(![0,1].includes(d)||!Number.isSafeInteger(q)||q<0||
     !Number.isSafeInteger(c)||c<9*q+3||!/^[01]*$/.test(commands))
    throw Error("Use a switch bit, q ≥ 0, a count ≥ 9q+3 and binary commands.");
  const prefix=control(d,q,commands);
  const body=compassSeed("",c).data;
  const left=sequence(101,i=>stock(43-prefix.length-i));
  return row(prefix+body,-prefix.length,left);
}
