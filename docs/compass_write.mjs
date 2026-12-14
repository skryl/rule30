// Prepare a stationary program from its commands and initial right word.
// The ordinary crop covers the detector through the last command.
// Pass full=true for the complete finite patch and the exact exteriors.
import {row} from "./engine.mjs";

import {boot, marker, restore, reverse, sequence, stock} from "./compass_scanner.mjs";

// Gate bit 2*A+B gives the third reading after writes A,B.
export const compassWriteWords=[38,15,28,31,68,39,3,17,78,4,19,8,30,0,9,7];
const known=sequence(655,i=>stock(-1-i));
const timings=new Map();
const cache=new Map();

function columns(command) {
  if(timings.has(command))return timings.get(command);
  const m=Number("01".includes(command)), d=Number("1I".includes(command));
  const header=known+(1-m)+(1-d);
  const b=Array.from({length:950},(_,t)=>stock(-656,t)^m);
  b.push(m,1-m,m);
  const c=Array.from({length:950},(_,t)=>stock(-655,t));
  c.push(0,1);
  const a=[1-d];
  for(let i=0;i<952;i++)a.push(a[i]^(b[i]|c[i]));
  const pack=x=>BigInt("0b"+x.reverse().join(""));
  const result={header,a:pack(a),b:pack(b)};
  timings.set(command,result);
  return result;
}

function extend(command,w) {
  const reset="010"+restore(boot(w),5,10n,21n);
  const {header,a,b}=columns(command);
  return header+restore(boot(reset),953,a,b);
}

function tape(program,full) {
  const n=program.length;
  const offset=-240-(((26340*n-240)%101+101)%101);
  const width=full?340+24*2634*n:2634;
  let w=sequence(width,i=>{
    const j=-1-i-offset;
    return j<0?stock(j):marker[j]??"0";
  });
  for(let i=n-1;i>=0;--i) {
    const key=n+"."+program.slice(i);
    if(!full&&cache.has(key))w=cache.get(key);
    else {
      w=extend(program[i],w);
      if(!full) {
        if(cache.size>=24)cache.delete(cache.keys().next().value);
        cache.set(key,w);
      }
    }
  }
  if(full) {
    let cut=w.length;
    while(cut&&+w[cut-1]===stock(-cut))--cut;
    w=w.slice(0,cut);
  }
  return w;
}

export function compassWriteSeed(value=17,program="11S",full=false) {
  if(!Number.isSafeInteger(value)||value<0||typeof program!=="string"||!/^[01SI]*$/i.test(program))
    throw Error("Use a nonnegative input and commands 0, 1, S or I.");
  const w=tape(program.toUpperCase(),full);
  const tail=sequence(101,i=>stock(-w.length-1-i));
  return row(reverse(w)+marker+reverse(value.toString(2)),-w.length,tail);
}
