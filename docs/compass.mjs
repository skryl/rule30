// Same 101-site stock for both directions and every finite program.
import {row} from "./engine.mjs";

const stock = 863665196630573900275863889223n;
const get = (j,t=0) => Number((stock>>BigInt(((95+j+11*t)%101+101)%101))&1n);
const sequence = (n,f) => Array.from({length:n},(_,i)=>f(i)).join("");
const bare = sequence(101,d=>get(-1-d));
const repeat = n => bare.repeat(Math.ceil(n/101)).slice(0,n);
const reverse = s => [...s].reverse().join("");
const timeline = j => BigInt("0b"+reverse(sequence(820,t=>get(j,t))));
const near = timeline(-940), far = timeline(-939), mask = (1n<<820n)-1n;

function inverse(target) {
  let a=near,b=far,out="";
  for(const bit of target) {
    let v=a|b;
    for(let k=1n;k<820n;k<<=1n)v^=v<<k;
    const u=BigInt(bit)^((v>>819n)&1n);
    out+=u?"1":"0";
    b=a; a=((v<<1n)^-u)&mask;
  }
  return out;
}

// At tick 820i, put x=-120i. The command is NOT site x-1 and the
// zero flag is site x+3. A positive count c has its marker at x+202c-2.
export function compassSeed(commands="1001",count=0) {
  if(!/^[01]*$/.test(commands)||!Number.isSafeInteger(count)||count<0)
    throw Error("Enter binary commands and a nonnegative count.");
  const gap=count?202*count-5:0;
  const body=sequence(gap,j=>get(j))+reverse((count?17:20123965+(2<<25)).toString(2));
  let prefix="";
  for(const cmd of reverse(commands.replace(/0+$/,""))) {
    const n=prefix.length?prefix.length+24*820:0;
    const target=prefix+repeat(n).slice(prefix.length);
    prefix=String(1-Number(cmd))+repeat(940).slice(1)+inverse(target);
    const bg=repeat(prefix.length);
    let cut=prefix.length;
    while(cut&&prefix[cut-1]===bg[cut-1])cut--;
    prefix=prefix.slice(0,cut);
  }
  const left=sequence(101,j=>get(-1-prefix.length-j));
  return row(reverse(prefix)+body,-prefix.length,left);
}
