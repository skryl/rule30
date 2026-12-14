import {transfer} from "./memory-data.mjs";
import * as data from "./growth-data.mjs";
const reverse=s=>[...s].reverse().join("");
const bits=(v,n)=>v.toString(2).padStart(n,"0");

// A turn consumes 19 cells and takes 13 ticks. Once all 26 inverse
// bits agree with the period, the remaining earlier sites agree as well.
export function dualPrefix(program,twin=null){
  const ground=data.dualDock+transfer.left.repeat(4);
  let tail="";
  function prepend(q){
    if(q===data.dualClock&&!tail)return;
    let word=bits(q,19),end=19;
    for(let i=0;i<ground.length-19;i++){
      let y=q<<1;
      for(let k=0;k<13;k++)y^=(y>>>1)|(y>>>2);
      const bit=(y&1)^(i<tail.length?tail[i]:ground[i]);
      q=((q<<1)|bit)&0x3ffffff;
      word+=bit;
      if(bit!==+ground[i+19])end=i+20;
      if(i>=tail.length&&i+20>=end+26){tail=word.slice(0,end);return;}
    }
    throw Error("The prefix failed to synchronize.");
  }
  for(const cmd of program.slice().reverse()){
    if(twin){
      for(let k=0;k<49;k++)prepend(data.dualClock);
      for(const q of twin[cmd].slice().reverse())prepend(q);
      continue;
    }
    const [q,r,a]=data.dualCode[parseInt(cmd,2)];
    for(let k=0;k<47;k++)prepend(data.dualClock);
    prepend(data.dualAdjust[a]);
    for(let k=0;k<46;k++)prepend(data.dualClock);
    prepend(r);prepend(q);
  }
  for(let i=0;i<(twin?34:32);i++)prepend(data.dualClock);
  const length=272+12238*Math.max(0,Math.ceil((tail.length-272)/12238));
  return reverse(tail+ground.slice(tail.length,length));
}