// On the two unedited orbits, site 202+k at tick 10*k+4 differs
// for at least one k in every ten consecutive choices.
import {row} from "./engine.mjs";
import {sequence,stock} from "./compass_scanner.mjs";

export function compassPhaseSeed(bit=1) {
  if(bit!==0&&bit!==1)throw Error("Use a single input bit.");
  return row(sequence(2,i=>stock(186+i))+bit,200,
    sequence(101,i=>stock(199-i)),sequence(101,i=>stock(189+i)));
}

// Return one Boolean per ten-tick advance. The 0xb8 bit test is
// the literal Rule 30 output at site 202+k and tick 10*k+4.
export function phaseSamples(count=32,bit=1) {
  if((bit!==0&&bit!==1)||!Number.isSafeInteger(count)||count<0)
    throw Error("Use a nonnegative count and a single input bit.");
  const n=11*count+3;
  let x=BigInt("0b"+sequence(n,i=>i===n-1?bit:stock(188+n-1-i)));
  return Array.from({length:count},()=>{
    const v=(0xb8>>Number(x&7n))&1;
    x=(x<<14n)|9043n;
    for(let j=0;j<10;++j)x^=(x>>1n)|(x>>2n);
    x>>=5n;
    return v;
  });
}

// For the active tap, n determines a time and the common left control.
// A matching delay in the next twelve returns the bit unchanged.
export function phaseDelay(minimum=0) {
  if(!Number.isSafeInteger(minimum)||minimum<0)
    throw Error("Use a nonnegative lower bound.");
  const colors=phaseSamples(35+minimum);
  for(let n=minimum;n<minimum+12;++n)if(!colors[22+n]&&colors[23+n])return n;
  throw Error("No eligible delay.");
}
