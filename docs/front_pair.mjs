// Prepare all commands before running Rule 30, as in PairComputer.lean.
import {row} from "./engine.mjs";
const mask=n=>(1n<<BigInt(n))-1n;
const tick=w=>w^((w>>1n)|(w>>2n));
const bits=(v,n)=>v.toString(2).padStart(n,"0");
const reverse=s=>[...s].reverse().join("");

// The lower 1963 bits of strip("N") in front_pair.py.
const nand=0x4e60c9f6c01c3a193a5f61e34475f860f501d13a730851093983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc19398327n;

function boundary(w,n) {
  let a=0n,b=0n;
  for(let i=0n;i<n;i++) {
    a|=(w&1n)<<i; b|=((w>>1n)&1n)<<i; w=tick(w);
  }
  return [a,b,mask(n),BigInt(n-1)];
}
function inverse(target,[a,b,m,last]) {
  let out="";
  for(const bit of target) {
    let v=a|b;
    for(let k=1n;k<=last;k<<=1n)v^=v<<k;
    const u=BigInt(bit)^((v>>last)&1n);
    out+=u?"1":"0";
    b=a; a=((v<<1n)^-u)&m;
  }
  return out;
}

let fixed;
function prepare() {
  if(fixed)return fixed;
  let w=500431n*mask(4750)/mask(19);
  for(let t=0;t<1952;t++)w=tick(w);
  const off=w>>2050n;
  for(let t=1952;t<2045;t++)w=tick(w);
  const input=(w>>1302n)&mask(1451)&~(5n<<863n);
  fixed={input,launch:boundary(input,687),
    T:[bits(off&mask(243),243),boundary(off,195)],
    N:[bits(nand,1963),boundary(((off>>243n)<<1963n)|nand,1560)]};
  return fixed;
}

// At t=687, X is at 0 and Y at 34. The bit at X-29 is 1 for T.
// N takes 1560 ticks and moves 403 sites left. T takes 195 and moves 48.
export function pairSeed(commands="NNNNNN",input="11") {
  if(!/^[NT]*$/.test(commands)||!/^[01]{2}$/.test(input))throw Error("Enter N or T commands and two input bits.");
  const f=prepare();
  let program="";
  for(const c of reverse(commands))program=f[c][0]+inverse(program,f[c][1]);
  const header=f.input|(BigInt(input[0])<<863n)|(BigInt(input[1])<<865n);
  const data=reverse(bits(header,1451)+inverse(program,f.launch));
  return row(data,-688-program.length);
}
