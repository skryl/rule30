// Binary layouts in TwoSixValveJoint and TwoSixValveFixed. Register
// samples and alarm dates come from cells of the same Rule 30 cone.
import {evolve,row} from "./engine.mjs";
import {nineCounter} from "./two-counter-nine.mjs";
import {beatCounter} from "./two-counter-beat.mjs";
import {foldCounter} from "./two-counter-fold.mjs";
import {returnCounter} from "./two-counter-return.mjs";

export const counterModes={
  joint:"Two independent controls",
  early:"A seven-tick halt",
  nine:"Program two trits",
  return:"Three loops and a live transfer",
  beat:"The missing beat at site 2",
  fold:"Repeated X and Y transfers",
  fixed:"Overwrite a binary input",
};
export const instructions=["DEC X","DEC Y","DEC X","INC X","HALT","INC Y"];

const joint={
  offset:64,stride:19,shift:6,site:5,pattern:"1101",turn:10,end:37,
  // Physical sites at the four instruction boundaries, including
  // six one-hot program label bits in the last column.
  taps:[
    [0,11,13,[0,27,27,27,27,27]],
    [10,22,9,[27,14,8,27,27,27]],
    [11,12,14,[15,27,27,9,8,27]],
    [12,23,19,[27,27,13,27,27,16]],
  ],
};
const early={
  offset:32,stride:17,shift:5,site:3,pattern:"10111",turn:6,end:24,
  // Convert from the moving frame to physical sites.
  taps:[
    [0,8,4,[0,11,11,11,11,11]],
    [6,6,1,[11,8,2,11,11,11]],
    [7,5,3,[8,11,11,2,0,11]],
    [8,8,4,[11,11,2,11,11,8]],
  ].map(([t,x,y,l])=>[t,t+x,t+y,l.map(j=>t+j)]),
};

const little=(n,w)=>[...n.toString(2).padStart(w,"0")].reverse().join("");

function encode(spec,x,y){
  const a=Math.max(0,x-1),b=Math.max(0,y-1);
  const width=Math.max(1,32-Math.clz32(Math.max(x,y)));
  let data=little(spec===joint?16783+2048*(x>0)+8192*(y>0):1711+256*(x>0)+16*(y>0),spec.offset);
  for(let i=0;i<width;i++)
    data+=little((spec===joint?176912:97350)+((a>>i)&1)+(((b>>i)&1)<<spec.shift),spec.stride);
  if(spec===early)data+=little(10,17);
  return row(data,0,"01");
}

function decode(sim,spec,[t,loX,loY,labels]){
  const pc=labels.findIndex(j=>sim.cell(t,j));
  if(pc<0||labels.filter(j=>sim.cell(t,j)).length!==1)throw new Error("Invalid physical label");
  let x=sim.cell(t,loX),y=sim.cell(t,loY);
  for(let i=0;i<=16;i++){
    const j=t+spec.offset+spec.stride*i;
    const stop=spec===joint?!sim.cell(t,j+9)&&!sim.cell(t,j+12):sim.cell(t,j+1)!==sim.cell(t,j+2);
    if(stop)return {t,pc,x,y,loX,loY};
    x+=sim.cell(t,j)*2**i;
    y+=sim.cell(t,j+spec.shift)*2**i;
  }
  throw new Error("Missing counter terminator");
}

export function twoCounter(mode="joint",x=3,y=0,edit="none",program){
  if(mode==="nine"){
    if(edit!=="none")throw Error("This mode takes a program, with no diagnostic edits.");
    return nineCounter(x,y,program);
  }
  if(mode==="beat")return beatCounter(x,y,edit);
  if(mode==="fold"||mode==="fixed")return foldCounter(x,y,edit,mode==="fixed");
  if(mode==="return")return returnCounter(x,y,edit);
  if(!Object.hasOwn(counterModes,mode))throw new Error("Unknown counter layout");
  if(![x,y].every(n=>Number.isInteger(n)&&n>=0&&n<=65535))throw new Error("Use counters from 0 to 65535");
  const spec=mode==="joint"?joint:early;
  if(!(spec===joint?["none","x","y","xy"]:["none","x"]).includes(edit))
    throw new Error("Unknown control edit");
  const {turn,site,pattern,end}=spec;
  const pins=[8,spec===joint?9:7];
  const sites=pins.filter((_,i)=>edit.includes("xy"[i]));
  const flips=new Map(sites.length?[[turn,sites]]:[]);
  const sim=evolve(encode(spec,x,y),end,-180,450,flips);
  const controls=pins.map(j=>sim.cell(turn,j));
  const sent=controls.map((bit,i)=>bit^Number(sites.includes(pins[i])));
  const records=[];
  for(const taps of spec.taps){
    if(sites.length&&taps[0]>turn)break;
    const record=decode(sim,spec,taps);
    records.push(record);
    if(record.pc===4)break;
  }
  const window=t=>sim.read(t,site,pattern.length);
  const hits=[];
  for(let t=0;t<=end;t++)if(window(t)===pattern)hits.push(t);
  return {...sim,mode,x,y,edit,pins,turn,site,pattern,controls,sent,records,hits,window,
    checkpoints:[0,turn,turn+1,turn+2,end],pauseAtSamples:500,
    center:()=>7,regions:t=>[
      ...(t===turn?pins.map(j=>[j,1,"pulse"]):[]),
      [site,pattern.length,"data"],
    ]};
}
