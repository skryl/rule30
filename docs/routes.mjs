import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {frontReplay} from "./front.mjs";
import {dualPrefix} from "./prefix.mjs";
import {transfer} from "./memory-data.mjs";
import {dualData} from "./growth-data.mjs";
import * as data from "./controller-data.mjs";

const check=ok=>{if(!ok)throw Error("The physical route lost its result.");};
const reverse=s=>[...s].reverse().join("");
const pair=k=>k.toString(2).padStart(2,"0");

export function front(p){
  const {sim,arrivals,checkpoints,events:reads}=frontReplay(p.word,p.state?"imp":"nand",5);
  const events=[point(sim,0,-20,4,[3,p.state?2:0],"In","Two inputs",
    "X is at −17. Moving Y between −20 and −18 selects the gate. The same period of 19 cells extends to the left.","X · Y")];
  const [x,y]=[...p.word].map(Number);
  const z=p.state?x|(1-y):1-(x&y);
  for(const {t,changed} of reads.slice(0,2)){
    for(const k of [113,139])events.push(point(sim,t+k,t+k-19,4,[3,2,1,0],k===113?"Old":"New",k===113?"Moving bank":"One write",
      k===113?"The same input X chooses between two moving cells. The next sample shows the selected change.":
      `The bank flipped ${changed}. While this happens another signal is on its way to the left.`,"A X Y T"));
  }
  for(const [i,r] of arrivals.entries()){
    const c=checkpoints[i];
    check(c.bit===z&&r.bit===z&&!r.background&&c.fresh&&r.fresh);
    events.push(point(sim,c.t,c.p,1,[0],"R"+i,"Moving coordinate",
      "If we follow this site back one step left for every tick, it has only seen the original periodic background until now.","Gate answer"));
    events.push(point(sim,r.t,r.p,1,[0],"S"+i,"Fresh fixed site",
      `Every earlier tick here and to the left matched the original background. The background now has 0. The gate writes ${r.bit} at ${r.p}.`,"Gate answer"));
  }
  return finish(sim,p,events,{span:85,arrivals});
}

// Compile a finite causal window. Invert one tick per bit of the
// boundary history using a byte table for each two-bit right context.
const inverse=Uint8Array.from({length:1024},(_,i)=>{
  let right=i>>8;
  for(let k=7;k>=0;k--)right=(right<<1)|(((i>>k)&1)^!!(right&3));
  return right&255;
});
function compile(ops){
  const size=240*ops.length,tape=new Uint8Array(size);
  let n=0;
  for(const name of reverse(ops)){
    for(const [code,width,ticks] of data.moves[name].slice().reverse()){
      let u=code;
      const ends=[];
      for(let i=0;i<ticks;i++){
        ends.push(u&3);u^=(u>>>1)|(u>>>2);
      }
      // Each tick needs only the low two bits of the previous
      // boundary. Use little-endian bytes aligned to the current end.
      const start=(8-n%8)%8,buf=new Uint8Array((start+n)/8);
      for(let i=0;i<n;i++)buf[(i+start)>>3]|=tape[i]<<((i+start)%8);
      for(const r of ends.reverse()){
        let right=r;
        for(let j=buf.length-1;j>=0;j--)buf[j]=right=inverse[((right&3)<<8)|buf[j]];
      }
      for(let i=0;i<n;i++)tape[i]=(buf[(i+start)>>3]>>((i+start)%8))&1;
      for(let i=0;i<width;i++)tape[n++]=(code>>>i)&1;
    }
  }
  check(n===size);
  return tape.join("");
}

export function live(p){
  const tables=p.word.split("/");
  if(tables.length>6||tables.some(w=>!/^[0-3]{4}$/.test(w)))throw Error("Use 1 to 6 groups of four digits from 0 to 3, separated by /.");
  const ops=tables.map(w=>data.ops[w]).join(""),left=compile(ops);
  const seed=row(left+data.states[p.state],-left.length),edit=[5,(p.state>>1)?5:9];
  const sim=packedOrbit(seed,1950*tables.length,-1170*tables.length-550,550,p.flip?new Map([edit]):undefined);
  const events=[],decisions=[];
  let index=p.state;
  for(let i=0;i<=tables.length;i++){
    const t=i*1950,j=-1170*i;
    check(sim.read(t,j,14)===data.states[index]);
    const register=point(sim,t,j,14,[4],"Q"+i,i?"Next state":"First state",
      `The fourteen-cell code represents ${pair(index)}. ${i===tables.length?"The program has finished.":"The bit at offset 4 selects which site the circuit will read next."}`,"State");
    register.value=pair(index);events.push(register);
    if(i===tables.length)break;
    const c=sim.cell(t,j+4),first=j+(c?5:9),u=sim.cell(t+5,first),change=!i&&p.flip;
    const b=sim.cell(t+150,j-86),second=j+(b?-85:-81);
    check(c===(index>>1)&&u===(c^(index&1))&&b===(c^u^change));
    events.push(point(sim,t+5,first,1,[0],"1","First read",
      `The selector ${c} chose site ${first}. ${change?"Invert the bit now. This will redirect the second read.":"Its bit is the XOR of the two inputs."}`,"Selected cell"));
    events.push(point(sim,t+150,j-86,1,[0],"B","Next selector",
      `This bit now chooses site ${second}. Changing the first read selects the other address.`,"Second address bit"));
    const v=sim.cell(t+155,second);
    check(v===(b^c));
    events.push(point(sim,t+155,second,1,[0],"2","Second read",
      `The second selected bit is ${v}. Together the two visits send state ${c}${b} to the transition circuit.`,"Selected cell"));
    const k=2*c+b,next=+tables[i][k];
    check(sim.read(t+300,j-180,14)===data.states[k]);
    const action=point(sim,t+300,j-180,14,[4],"Map","Apply the table",
      `Input ${pair(k)} selects digit ${k+1} of ${tables[i]}. Eleven operations will send ${pair(next)} to the next state.`,"Table input");
    action.value=pair(k);events.push(action);
    decisions.push({t,first,second,k,next});
    index=next;
  }
  return finish(sim,p,events,{span:82,decisions,edit,comparison:155});
}

export function twin(p){
  const commands=p.word.split("/");
  if(commands.length>6||commands.some(s=>!/^[01]{2}$/.test(s)))throw Error("Use 1 to 6 pairs CZ separated by /.");
  const left=dualPrefix(commands,data.twin),raw=[...dualData];
  raw[21]=p.state>>1;raw[32]=p.state&1;
  const seed=row(left+raw.join(""),-left.length,transfer.left);
  const n=commands.length+3,edit=[507,-162];
  const sim=packedOrbit(seed,530+676*(n-1),-312*n-700,580,p.flip?new Map([edit]):undefined);
  const events=[point(sim,0,21,12,[0,11],"In","Initial NAND",
    "Sites 21 and 32 supply the initial pair. The separate command list chooses what each later gate does with the result.","A · B")];
  const chain=[];
  let g=sim.cell(420,-120);
  check(g===1-(raw[21]&raw[32]));
  events.push(point(sim,420,-120,1,[0],"G","First result","The next gate receives this physical NAND bit.","G"));
  for(let i=0;i<n;i++){
    const k=34+52*i,t=13*k,j=-6*k,[c,z]=[...(commands[i]??"10")].map(Number);
    const first=point(sim,t+47,j+24,28,[21,27,0],i,"Three gate cells",
      `Control ${c}, previous result ${g} and stored bit ${z} lie on three distinct rays. ${i>=commands.length?"The repeated background supplies 10.":""}`,"C · G · Z");
    const second=point(sim,t+51,j+28,26,[21,25,0],"=","Read again",
      "The first input has become an equality test. The NAND value is preserved. Each ray moved four sites to the right.","Equal · G · Z");
    const output=point(sim,t+65,j+42,1,[0],"F","Write on Z",
      `The target is now ${z} XOR NAND(${c}, ${g}). ${!i&&p.flip?"Only this cell is inverted in the comparison.":"The next gate gets this bit as G."}`,"Result");
    check(first.value===`${c}${g}${z}`&&second.value===`${+(c===g)}${g}${z}`);
    check(+output.value===(z^(1-(c&g))));
    events.push(first,second,output);
    const next=sim.cell(t+84,j+36);
    check(next===(output.value^(!i&&p.flip)));
    events.push(point(sim,t+84,j+36,1,[0],"→","Forward the bit",
      "A new site now carries the result. Follow it to the high input of the next gate.","Next G"));
    chain.push({t,c,z,g,next});g=next;
  }
  return finish(sim,p,events,{span:85,chain,edit,comparison:1165});
}
