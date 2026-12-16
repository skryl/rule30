// The playback view spans a whole orbit. Only the viewport and the read
// annotations move. A tick always addresses the same physical row.
export const samples=(start,n,stride)=>Array.from({length:n},(_,i)=>start+i*stride);
const bounded=(a,b)=>Math.min(a,b);
function windowed(rom,end,stride,limit,look){
  const index=t=>bounded(limit,Math.floor(t/stride));
  // Neighbouring rows normally use the same handful of instruction reads.
  const recent=new Map();
  function probes(t){
    const k=index(t);
    if(!recent.has(k)){
      if(recent.size>=96)recent.delete(recent.keys().next().value);
      recent.set(k,look(k).sort((a,b)=>a.tick-b.tick));
    }
    return recent.get(k);
  }
  function sample(t){
    const list=probes(t);
    return list.find(p=>p.tick>=t&&p.tick-t<7)??list.findLast(p=>p.tick<=t)??list[0];
  }
  const read=(t,x,n)=>Array.from({length:n},(_,j)=>rom.cell(t,x+j)).join("");
  const checkpoints=samples(0,limit+1,stride);
  if(checkpoints.at(-1)<end)checkpoints.push(end);
  return {end,checkpoints,siteAxis:true,cell:rom.cell,read,index,probes,sample,stride,
    center(t){const p=sample(t);return p?p.site+t-p.tick:t;},
    regions(t){
      const p=sample(t);
      if(!p)return [];
      const start=26*p.tile+t;
      const group=probes(t).filter(q=>q.tick===t&&q!==p);
      return [[start+p.tap,1,"data"],...group.map(q=>[q.site,1,"data"]),[start,26,"pulse"]];
    }};
}
export function tagOrbit(f){
  // An empty starting word has no commands. Show the idle tile instead.
  return windowed(f.reader.rom,Math.max(6,17*f.end),17,f.end,k=>
    f.reader.observe(k,f.read(k)?1:0).list);
}
export function counterOrbit(run){
  const limit=run.history.length-1,stride=(run.reader.width+1)*17;
  const pc=run.history[limit].pc;
  const stopped=(run.code[pc]?.[0]??"stop")==="stop";
  const orbit=windowed(run.reader.rom,limit*stride+(stopped?6:0),stride,limit,k=>run.reader.observe(k).list);
  // Go straight to the last STOP read when stepping by instruction.
  if(stopped&&limit)orbit.checkpoints.splice(-2,1);
  return orbit;
}

// A receiver decides using literal cells. Observation times for explaining
// the source program never enter this test. Simulated continuations beyond
// the first report remain available in the independent diagnostic panel.
export function fixedOrbit(sim,alarm,events,detector,space=0){
  const end=alarm??sim.end;
  const checkpoints=Array.from(new Set([0,...events.map(e=>e.tick),end])).filter(t=>t<=end).sort((a,b)=>a-b);
  const index=t=>Math.max(0,events.findLastIndex(e=>e.tick<=t));
  return {end,cell:sim.cell,read:sim.read,siteAxis:true,checkpoints,index,detector,
    focus:null,span:space,center(){return this.focus??detector;},
    regions(t){
      const e=events[index(t)];
      const out=[[detector,1,"data"]];
      if(e?.tick===t)out.unshift([e.site,e.width||1,"pulse"]);
      return out;
    },
    watchWindow(t){return alarm!==null&&t>=alarm?{site:detector,first:Math.max(0,alarm-1)}:null;}
  };
}
