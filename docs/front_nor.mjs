// Compile the finite-support NAND to NOR orbit of PulseComputer.lean.
// Bit i of a packed integer is site i-width at time zero.
import {row} from "./engine.mjs";
const mask=n=>(1n<<BigInt(n))-1n;
const tick=w=>w^((w>>1n)|(w>>2n));
const bits=(v,n)=>v.toString(2).padStart(n,"0");
const reverse=s=>[...s].reverse().join("");

// This 1477-bit strip equals (not_word() >> 1302) & ((1 << 1477)-1)
// in front_nor.py. It is independent of both inputs and all payloads.
const inverter=0x13983273064e60c9cc193983273064e60c9cc193983273064e60c9cc1939832717aa6656acb0247c5bb842f3fafa4f2bb35d3e010aafbee2a5f6bb21e7ee815a99bc3516fb9abe42290e9516f30f7d1bd6b98d55506b0348f9c20c1305a0b1509add9d81f8d66ccf0b25dcd22cf1bd83e25d976f43d9881fb0cfe9f2205270f589ae4fb2c20a23ba8c394d74c32227a7241ecdaacb06479e6aea14bd0695d38ff3288042c2a262010b0a8988042c2a262010b0a8988042c2a2n;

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
  for(let t=0;t<9;t++)w=tick(w);
  const input=(w>>2293n)&~(13n<<2437n);
  for(let t=9;t<1952;t++)w=tick(w);
  const off=w>>1302n;
  fixed={input,launch:boundary(input,1943),or:boundary(off,780),
    not:boundary(((off>>991n)<<1477n)|inverter,1170),
    strip:[313261n,51117n].map(v=>bits((off&mask(991))^(v<<972n),991))};
  return fixed;
}

// A result is sampled at time 1943+1950*k, site -513-518*k.
// For k<payload.length, two sites to its left are the next operand.
export function norSeed(payload="00101",input="11") {
  if(!/^[01]+$/.test(payload)||!/^[01]{2}$/.test(input))throw Error("Enter a binary payload and two input bits.");
  const f=prepare();
  let program="";
  for(const c of reverse(payload)) {
    program=bits(inverter,1477)+inverse(program,f.not);
    program=f.strip[c]+inverse(program,f.or);
  }
  const header=f.input|(BigInt(input[0])<<2440n)|(BigInt(input[1])<<2437n);
  const data=reverse(bits(header,2457)+inverse(program,f.launch));
  return row(data,-data.length);
}
