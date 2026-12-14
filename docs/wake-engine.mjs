import {evolve, row} from "./engine.mjs";
import {A, B} from "./packet-engine.mjs";

export const DEFAULT_BITS="11011101";
export const MAX_BITS=16;
export const WIDTH=244, TICKS=156, DEPTH=5;
const SHIFT=TICKS-WIDTH, SIZE=245, START=DEPTH*TICKS;

// Gate f uses bit 2*a+b of its truth table. Here a is the older input.
// The physical site at t+10 is j+10+TAPS[f].
export const TAPS=[71,66,80,57,77,56,61,51,55,60,58,69,64,59,65,72];
export const LINKS={
  nand:{gate:7,sourceTick:10,sourceSite:61,resultTick:161,resultSite:40},
  right:{gate:13,sourceTick:11,sourceSite:60,resultTick:179,resultSite:62},
};

// Construct the lookup from physical packet runs only
// once per packet specification. Every push fixes 245 output cells, even
// when nothing is assumed about the continuation on the right.
const readers=new WeakMap();
function reader(spec) {
  if(readers.has(spec))return readers.get(spec);
  const packets=["hold","set"].map(name=>[...spec.commands[name][0]].map(tile=>tile==="A"?A:B).join(""));
  if(spec.width!==WIDTH||spec.ticks!==TICKS||packets.some(p=>p.length!==WIDTH))
    throw new Error("Expected the single-bit packet machine");
  const sample=(data,t)=>evolve(row(data),t,t,t+SIZE-1).read(t,t,SIZE);
  const warm=sample(packets[0].repeat(DEPTH)+spec.states[1],START);
  let words=[warm];
  for(let i=0;i<DEPTH;i++)words=words.flatMap(w=>packets.map(p=>sample(p+w,TICKS)));
  const lookup=new Map(words.map((word,s)=>[word.slice(11),s]));
  if(lookup.size!==32||warm!==words[0])throw new Error("Inconsistent wake encodings");
  const result={packets,lookup};
  readers.set(spec,result);
  return result;
}

export function wake(spec,bits=DEFAULT_BITS) {
  if(typeof bits!=="string"||!/^[01]+$/.test(bits)||bits.length>MAX_BITS)
    throw new Error(`Enter 1–${MAX_BITS} bits.`);
  const {packets,lookup}=reader(spec);
  // The first packet is nearest the original eleven-cell register.
  const commands="0".repeat(DEPTH)+bits+"0";
  const program=[...commands].reverse().map(c=>packets[c]).join("");
  const seed=row(program+spec.states[1],-program.length,[...packets[0]].reverse().join(""));
  const last=START+bits.length*TICKS;
  // Include the final two downstream reads and the complete archive on
  // the right. All ordinary samples come from this one literal evolution.
  const sim=evolve(seed,last+179,commands.length*SHIFT-220,last+20);
  const events=Array.from({length:bits.length+1},(_,k)=>{
    const tick=START+k*TICKS,site=(DEPTH+k)*SHIFT;
    const visible=spec.states.indexOf(sim.read(tick,site,11));
    const state=lookup.get(sim.read(tick,site+11,SIZE-11));
    if(visible!==1||state===undefined)throw new Error(`Unknown word at tick ${tick}`);
    const history=state.toString(2).padStart(DEPTH,"0");
    const gates=TAPS.map(offset=>sim.cell(tick+10,site+10+offset));
    const next=["hold","set"][packets.indexOf(sim.read(tick,site-WIDTH,WIDTH))];
    if(!next)throw new Error(`Unknown packet at tick ${tick}`);
    const links={};
    for(const [name,p] of Object.entries(LINKS)){
      links[name]=sim.cell(tick+p.sourceTick,site+p.sourceSite);
      links[name+"_result"]=sim.cell(tick+p.resultTick,site+p.resultSite);
    }
    return {tick,site,visible,state,history,gates,next,...links};
  });
  const archive=sim.read(last+10,events.at(-1).site+21,(DEPTH+bits.length)*WIDTH);
  return {...sim,bits,events,archive};
}

export function bank(sim,gate=7) {
  if(!Number.isInteger(gate)||gate<0||gate>15)throw new Error("Unknown wake gate");
  const {events}=sim;
  const regions=new Map();
  for(const {tick,site} of events){
    regions.set(tick,[[site,11,"pulse"],[site+11,SIZE-11,"data"]]);
    regions.set(tick+10,TAPS.map((offset,i)=>[site+10+offset,1,i===gate?"pulse":"data"]));
  }
  return {...sim,mode:"bank",gate,span:118,end:events.at(-1).tick+10,
    checkpoints:[0,...events.flatMap(e=>[e.tick,e.tick+10])],
    center:t=>Math.round(t*SHIFT/TICKS)+54,
    regions:t=>regions.get(t)??[],
    index:t=>Math.min(events.length-1,Math.max(0,Math.floor((t-START)/TICKS))),
  };
}

// A probe follows a single link. The optional copy flips one site just
// after sampling it. Only the eleven-cell reader, not the wake, is known
// to be preserved at the following checkpoint after this intervention.
export function probe(sim,mode,k,flip=false) {
  if(!Object.hasOwn(LINKS,mode)||!Number.isInteger(k)||!sim.events[k])
    throw new Error("Choose an existing gate link and checkpoint");
  const p=LINKS[mode],event=sim.events[k];
  const {tick,site}=event;
  const sourceTick=tick+p.sourceTick,sourceSite=site+p.sourceSite;
  const resultTick=tick+p.resultTick,resultSite=site+p.resultSite;
  const readerTick=tick+TICKS,readerSite=site+SHIFT;
  const path=flip?evolve(sim.seed,resultTick,readerSite-200,250,new Map([[sourceTick,sourceSite]])):sim;
  const source=path.cell(sourceTick,sourceSite);
  const result=path.cell(resultTick,resultSite);
  const original=sim.cell(resultTick,resultSite);
  const preserved=path.read(readerTick,readerSite,11);
  return {seed:path.seed,cell:path.cell,read:path.read,flips:path.flips,mode,k,flip,event,
    sourceTick,sourceSite,source,input:source^Number(flip),resultTick,resultSite,result,original,
    readerTick,readerSite,preserved,span:125,end:resultTick,
    checkpoints:[0,tick,sourceTick,readerTick,resultTick],
    center(t){
      if(t<=tick)return Math.round(t*SHIFT/TICKS)+48;
      if(t===readerTick)return readerSite+5;
      return sourceSite+Math.round((resultSite-sourceSite)*Math.max(0,t-sourceTick)/(resultTick-sourceTick));
    },
    regions(t){
      if(t===sourceTick)return [[sourceSite,1,"pulse"]];
      if(t===resultTick)return [[resultSite,1,"data"]];
      if(t===readerTick)return [[readerSite,11,"data"]];
      return t===tick?[[site,11,"pulse"],[site+11,SIZE-11,"data"]]:[];
    },
  };
}

// The decoder receives only the block from the final gate sample. The
// right edge is blank. During an inverse scan each cell needs the two
// bits already reconstructed on its right.
function validate(block) {
  if(typeof block!=="string"||!/^[01]+$/.test(block)||block.length%WIDTH||block.length<WIDTH*DEPTH)
    throw new Error("Expected a complete archive");
}
export function popArchive(block) {
  validate(block);
  if(block.length===WIDTH*DEPTH)throw new Error("No earlier gate row");
  const n=block.length-WIDTH;
  const data=new Uint8Array(n+2);
  for(let i=0;i<n;i++)data[i]=Number(block[WIDTH+i]);
  for(let t=0;t<TICKS;t++){
    for(let i=n-1;i>=0;i--)data[i]^=data[i+1]|data[i+2];
  }
  return data.subarray(0,n).join("");
}

export function archiveGates(block) {
  validate(block);
  return TAPS.map(offset=>Number(block[offset-11]));
}

export function* history(block) {
  while(true){
    yield archiveGates(block);
    if(block.length===WIDTH*DEPTH)return;
    block=popArchive(block);
  }
}
