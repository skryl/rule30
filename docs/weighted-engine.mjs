import {packedBuffer} from "./kernel.mjs";
import {get, row} from "./engine.mjs";
import {A as shortTile, B as longTile} from "./packet-engine.mjs";

export const MACRO = {"+":"BP", "-":"NA", ".":"AA"};
export const SELECTOR = {"+":"AA", "-":"BA", ".":"AB"};
export const MODES = ["counter", "probes", "packets", "square", "phase"];
export const MAX_SQUARE = 4;
export const MAX_SIGNS = 12;
const flip = {"+":"-", "-":"+", ".":"."};
const expand = word => Array.from(word, c => c === "A" ? shortTile : longTile).join("");
const reverse = text => [...text].reverse().join("");
const sign = {"+":1,"-":-1,".":0};

export function opcodes(trit) {
  const {swap01,swap12,merge} = trit.commands;
  const base = [trit.ticks,trit.ticks,trit.ticks];
  return {
    A: [...swap01, base], B: [...swap12, base], M: [...merge, base],
    P: ["BBAABBBABABBABABAAA", swap12[1], [216,216,228]],
    N: ["BBBBABABBAAABBBAAAA", swap01[1], [216,204,216]],
  };
}

// Pack 32 adjacent cells per word, with the leftmost site in the low bit.
// Cache a subset of rows and recover intermediate rows with the same rule.
// Long clock experiments get a wider stride to bound replay memory.
export function packedOrbit(seed, end, min, max, flips, traceSite, strip=false) {
  const origin = min-end, width = max-min+1+2*end;
  const words = t => Math.ceil((width-2*t)/32);
  // One extra zero word keeps the JS fallback's final read in bounds.
  const {data,kernel}=packedBuffer(words(0)+1), saved = [];
  for (let i=0; i<width; i++) data[i>>>5] |= get(seed,origin+i) << (i&31);
  let active=words(0);
  while(active&&!data[active-1])active--;
  // In the moving frame an occupied cell can only move toward lower
  // indices. Reserve room for later edits even in a currently blank area.
  const changes=[...(flips?.keys()??[])].filter(t=>0<=t&&t<end).sort((a,b)=>a-b);
  // A diagnostic can substitute a whole field after one sample.
  // Both the scalar and SIMD paths must apply it before the same step.
  const patches=new Map();
  for(const t of changes){
    const sites=flips.get(t),indices=[];
    for(const x of Array.isArray(sites)?sites:[sites]){
      const i=x-origin-t;
      if(!Number.isInteger(i)||i<0||i>=width-2*t)throw Error("Flip outside the computed cone.");
      active=Math.max(active,(i>>>5)+1);
      indices.push(i);
    }
    patches.set(t,indices);
  }
  function patch(t){
    for(const i of patches.get(t))data[i>>>5]^=1<<(i&31);
  }
  // Blank words on the right never enter a snapshot. On long sparse
  // flights use the actual stored width to keep seeks responsive.
  const stride = Math.max(16,Math.ceil(end*Math.min(width,32*active)/300_000_000));
  function advance(t) {
    // Move the row origin one site right. Compute left to right so the
    // word to the right still belongs to the previous tick.
    if(patches.size&&patches.has(t-1))patch(t-1);
    const length = Math.min(active,words(t));
    let a=data[0];
    for (let i=0; i<length; i++) {
      const b=data[i+1];
      data[i] = a ^ ((a>>>1) | (b<<31) | (a>>>2) | (b<<30));
      a=b;
    }
  }
  let current=0;
  const move=t=>{
    if(!kernel){
      while(current<t)advance(++current);
      return;
    }
    // Advance whole intervals with SIMD. A diagnostic edit belongs just
    // after the sample, so a request for tick u still sees the old value.
    for(const u of changes){
      if(u<current)continue;
      if(u>=t)break;
      kernel.right(data.byteOffset,width-2*current,active,u-current);
      patch(u);
      current=u;
    }
    kernel.right(data.byteOffset,width-2*current,active,t-current);
    current=t;
  };
  // A literal temporal detector needs the entire column, even between
  // checkpoints. Sample it during the forward pass to avoid a second run.
  // Optional 32-site recorder for long runs. The clock is the low bit.
  // One forward pass also supplies the adjacent queue fields.
  let trace, traceWords;
  if(strip){
    if(!Number.isInteger(traceSite)||traceSite+31>max)throw Error("Recorder outside the computed cone.");
    traceWords=new Uint32Array(end+1);
  }
  if(traceSite!==undefined){
    if(!Number.isInteger(traceSite)||traceSite<min||traceSite>max)throw Error("Column outside the computed cone.");
    trace=new Uint8Array(end+1);
  }
  for(let t=0;t<=end;t+=trace?1:stride){
    move(t);
    if(trace){
      const i=traceSite-origin-t;
      const j=i>>>5, shift=i&31;
      const low=data[j]>>>shift;
      trace[t]=low&1;
      if(strip)traceWords[t]=shift?low|(data[j+1]<<(32-shift)):low;
    }
    if(t%stride===0)saved.push(data.slice(0,Math.min(active,words(t))));
  }
  move(end);
  const cell = (t,x) => {
    const i = x-origin-t;
    if (i<0 || i>=width-2*t || t<0 || t>end) throw Error("Site outside the computed cone.");
    if (current!==t) {
      const base = t-t%stride;
      if (current>t || current<base) {
        current=base;
        data.set(saved[base/stride]);
      }
      move(t);
    }
    return (data[i>>>5] >>> (i&31)) & 1;
  };
  const read = (t,x,n) => {
    let bits = "";
    for (let i=0; i<n; i++) bits += cell(t,x+i);
    return bits;
  };
  return {seed, end, origin, cell, read, flips, trace, traceWords};
}

// At the common read time, locate the first mismatch with the repeating
// 20-cell tile. No running balance, transition table or event is consulted.
export function decodeDisplacement(trit, bits) {
  const n = (bits.length-16)/40;
  const offset = [...bits].findIndex((bit,i) => bit !== longTile[i%20]);
  const phase = offset%20;
  const state = trit.states.findIndex(word =>
    [...word].findIndex((bit,j) => bit !== longTile[j]) === phase);
  const start = offset-phase;
  const raw = bits.slice(start,start+16);
  if (offset<0 || !Number.isInteger(n) || state<0 || raw!==trit.states[state])
    throw Error("No complete trit in the displacement window.");
  const site = start-20*n;
  return {state, site, raw, balance:site/20};
}

const guard=shortTile.repeat(2);

// Sample a moving row of ten cells. The first high at offset 9 determines
// the stop time. The reader has no access to a trit or a packet schedule.
function pollPhase(sim) {
  const polls=[];
  for(let tick=0; tick<=sim.end; tick+=12) {
    const raw=sim.read(tick,tick,10);
    const marker=+raw[9];
    polls.push({tick,site:tick+9,marker,raw});
    if(marker)return {polls,report:{tick,nand:+raw[0],parity:+raw[1]}};
  }
  throw Error("No high marker within the packet bound.");
}

// Use the measured trit checkpoints to validate the independently polled
// output. There is no further trit checkpoint after packet completion.
function phaseResult(sim,word,initial,start,events,polled) {
  const {polls,report}=polled, end=report.tick;
  const {tick:completed,balance,state}=events.at(-1);
  const parity=balance&1;
  if(end!==completed+24 || report.parity!==parity || report.nand!==1-(parity & Number(state===2)))
    throw Error("Phase NAND check failed.");
  for(const {tick} of polls) {
    if(tick>completed)break;
    const clock=(tick/12)%2?"1101":"1001";
    if(sim.read(tick,tick,32)!==clock+guard)throw Error(`Clock check failed at tick ${tick}.`);
  }
  const checkpoints=[...events.map(e=>e.tick),completed+12,end];
  const stepAt=t=>events.findLastIndex(e=>e.tick<=t);
  return {...sim,end,initial,start,word,n:word.length,mode:"phase",ops:[...word],
    events,checkpoints,stepAt,completed,balance,polls,report,probes:[],
    center:t=>t+5, regions:t=>[[t+9,1,"pulse"],[t,2,"data"]]};
}

export function weighted(trit, word, {mode="counter",state=1,right="0"}={}) {
  const phase = mode==="phase", rawMode = mode==="packets" || phase, test = mode==="probes", square = mode==="square";
  if (!MODES.includes(mode)) throw Error("Choose a counter mode.");
  if (typeof word!=="string" || !(rawMode?/^[ABMPN]*$/:/^[+.-]*$/).test(word))
    throw Error(rawMode ? "Use A, B, M, P or N." : "Use +, − or a dot.");
  if (square && word.length>MAX_SQUARE) throw Error(`Use up to ${MAX_SQUARE} signs for one probe.`);
  if (word.length>(rawMode?2:1)*MAX_SIGNS)
    throw Error(rawMode ? `Use up to ${2*MAX_SIGNS} packets.` : `Use up to ${MAX_SIGNS} signs.`);
  if (!Number.isInteger(state) || !trit.states[state] || (!rawMode && state!==1))
    throw Error("Signed words start in trit 1. Raw packets allow 0, 1 or 2.");
  if (typeof right !== "string" || !/^[01]+$/.test(right)) throw Error("Expected a binary tail.");

  const table = opcodes(trit);
  const m = word.length;
  const encode = s => [...s].map(c => MACRO[c]).join("");
  const ordinary = rawMode ? word : encode(word);
  const inverted = test || square ? encode([...word].map(c => flip[c]).join("")) : "";
  // One block per outer letter. Only copy the word, flip signs and select
  // swaps. The compiler never computes a signed count or its square.
  const first = square ? [...word].map(c =>
    SELECTOR[c]+ordinary+"B"+inverted+"B"+reverse(SELECTOR[c])).join("") : ordinary;
  const n = first.length;
  const start = phase ? 32+326*n : square ? 110*n+8*m*m : test ? 228*m : 118*n;
  const end = phase ? 228*n+24 : square ? 216*n+12*m*m : test ? 1332*m : 228*n;
  const wire = ops => [...ops].reverse().map(op => expand(table[op][0])).join("");
  const program = (test ? wire(inverted).repeat(2)+longTile.repeat(2*m) : "") + wire(first);
  const seed = phase ? row("1001"+guard+program+trit.states[state],0,"0",right)
    : row(program+trit.states[state],start-program.length,reverse(longTile),right);

  // Both the row and the two probe coordinates depend only on the input
  // letters and length. Run Rule 30 to completion before decoding anything.
  const base = test ? -456*m : 0, radius = 20*(square?m*m:test?m:n);
  // In phase mode the moving clock travels right at one site per tick.
  // Include a margin for both past and future rows at maximum zoom-out.
  const sim = phase ? packedOrbit(seed,end,end-384,end+384)
    : packedOrbit(seed,end,base-radius-192,base+radius+16+192);
  const polled = phase ? pollPhase(sim) : null;
  const schedule = square ? [[end,14]] : test ? [[444*m,14],[end,base+14]] : [];
  const probes = schedule.map(([tick,site]) =>
    ({tick,site,bit:sim.cell(tick,site),raw:sim.read(tick,site-14,16)}));
  const accepted = probes.length ? probes.every(p => p.bit===0) : null;
  const decoded = probes.length || phase ? null : decodeDisplacement(trit,sim.read(end,-20*n,40*n+16));

  // Check the physical state at every boundary against the packet law.
  // The intermediate positions are an overlay on the already computed orbit.
  const events = [];
  let tick=0, site=start, commands=0, tiles=0;
  function sample(expected, step) {
    const raw=sim.read(tick,site,16), observed=trit.states.indexOf(raw);
    if (observed!==expected) throw Error(`Unexpected trit at tick ${tick}.`);
    const balance=(tick-trit.ticks*commands-12*tiles)/12;
    events.push({tick,site,state:observed,raw,balance,...step});
  }
  sample(state,{op:null,pass:0,duration:0});
  function pass(ops,number) {
    for (let i=0; i<ops.length; i++) {
      const op=ops[i], from=events.at(-1).state;
      const [,transition,times]=table[op], duration=times[from];
      tick+=duration;
      site+=duration-trit.width;
      commands++;
      sample(transition[from],{op,pass:number,index:i,duration});
    }
  }
  function pad(until, label) {
    const duration=until-tick, count=duration/12;
    if (count<0 || !Number.isInteger(count)) throw Error("Invalid padding interval.");
    if (!count) return;
    tiles+=count;
    tick=until;
    site-=8*count;
    sample(events.at(-1).state,{op:"pad",pass:label,duration,count});
  }
  pass(first,1);
  if(phase)return phaseResult(sim,word,state,start,events,polled);
  const delay=events.at(-1).balance;
  if (test) {
    const afterPadding=tick+24*m;
    pad(444*m,"gap");
    pad(afterPadding,"gap");
    pass(inverted,2);
    pass(inverted,3);
  }
  pad(end,"tail");
  const balance=rawMode ? delay : [...word].reduce((h,c)=>h+sign[c],0);
  if (square) {
    if (delay!==balance*balance || site!==20*delay || events.at(-1).state!==1 || accepted!==(balance===0))
      throw Error("One-probe check failed.");
  } else if (delay!==balance) {
    throw Error("Signed word and trit timing disagree.");
  } else if (test) {
    if (accepted!==(balance===0) || site!==base-20*balance)
      throw Error("Two-probe check failed.");
  } else if (decoded.site!==site || decoded.state!==events.at(-1).state || decoded.balance!==balance) {
    throw Error("Displacement and trit timing disagree.");
  }

  const checkpoints=events.map(e=>e.tick);
  const stepAt=t=>events.findLastIndex(e=>e.tick<=t);
  const guide=t=>{
    const k=stepAt(t), e=events[k], next=events[k+1];
    return next ? e.site+Math.round((t-e.tick)*(next.site-e.site)/next.duration) : e.site;
  };
  const near=t=>probes.find(p=>Math.abs(t-p.tick)<144);
  const center=t=>{
    const x=guide(t)+8, p=near(t);
    return p ? x+(p.site-x)*(1-Math.abs(t-p.tick)/144) : x;
  };
  const regions=t=>{
    const k=stepAt(t), e=events[k], next=events[k+1], x=guide(t);
    const blocks=[[x,t===e.tick?16:1,"data"]];
    if (probes.length) {
      const p=near(t);
      if (p) blocks.unshift([p.site,1,"pulse"]);
    } else if (next && next.op!=="pad") {
      const edge=e.site-trit.width+t-e.tick;
      blocks.push([edge,x-edge,"pulse"]);
    }
    return blocks;
  };
  return {...sim,word,mode,initial:state,start,n,events,checkpoints,stepAt,center,regions,
    span:150,probes,accepted,decoded,balance,score:square?delay:null,ops:[...first]};
}
