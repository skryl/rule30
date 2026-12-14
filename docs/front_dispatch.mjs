// A raw write followed by an addressed read, with all options prepared at time zero.
import {row} from "./engine.mjs";
const mask=n=>(1n<<BigInt(n))-1n;
const tick=w=>w^((w>>1n)|(w>>2n));
const bits=(v,n)=>v.toString(2).padStart(n,"0");
const reverse=s=>[...s].reverse().join("");

// The four 1477-bit cards from DispatchSpec.lean, low bit on the left.
const load0=0x807da73064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc1939832730n;
const load1=0x887da73064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc193983273064e60c9cc1939832730n;
const choose0=0x13983273064e60c9cc0462e1209c475afc909c864b01286048e67c0714262552c431c43a8591b37983ecaf82f1f16a32b89d2aea2fe4f5f889df4837e2277d20df889df4837e2277d20df889df4837e2277d20df889df4837e2277d20df889df4837e2277d20df889df4837e2277d20df889df4837e2277d20df889df4837e2277d20df889df4837e2277d20df889df4837e2277d20df889df4837e2277d20df889df4837e2277d20df889df4837e2277d20df889df4837e22n;
const choose1=0x13983273064e60c9cc039140478001d57e79e75c4a08e921b4acf75c1704ae53183d8ee0af3d7bd24d23b3904b4aba8bf93d7e2277d20df889df4837e2277d20df889df4837e2277d20df889df4837e2277d20df889df4837e2277d20df889df4837e2277d20df889df4837e2277d20df889df4837e2277d20df889df4837e2277d20df889df4837e2277d20df889df4837e2277d20df889df4837e2277d20df889df4837e2277d20df889df4837e2277d20df889df4837e22n;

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
  for(let i=0;i<1952;i++)w=tick(w);
  const signal=(w>>2293n)<<1477n;
  for(let i=1952;i<2045;i++)w=tick(w);
  const input=(w>>1302n)&mask(1451)&~(5n<<863n);
  fixed={input,launch:boundary(input,687),
    low:[bits(load0,1477),bits(load1,1477)],
    high:[bits(choose0,1477),bits(choose1,1477)],
    left:boundary(signal|load0,1170),
    right:boundary(signal|choose0,1170)};
  return fixed;
}

// At tick t=687+2340i let x=-614i. The previous address is x+34.
// Inspect G,B,A at x-322,x-321,x-312 at t+1231. Output at x-580 at t+2340.
export function dispatchSeed(commands="111",address=0) {
  if(!/^[0-3]*$/.test(commands)||!/^[01]$/.test(String(address)))throw Error("Enter digits 0–3 and a binary address.");
  const f=prepare();
  let program="";
  for(const c of reverse(commands)) {
    program=f.high[1-(Number(c)>>1)]+inverse(program,f.right);
    program=f.low[Number(c)&1]+inverse(program,f.left);
  }
  const header=f.input|(1n<<863n)|(BigInt(address)<<865n);
  return row(reverse(bits(header,1451)+inverse(program,f.launch)),-688-program.length);
}
