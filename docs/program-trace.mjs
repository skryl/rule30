// All sample bits come from physical cells on the computed orbit.
export function point(sim,tick,site,len,taps,id,label,info,role="Bit") {
  const raw=sim.read(tick,site,len);
  const value=taps.length?taps.map(i=>raw[i]).join(""):"·";
  return {tick,site,taps,raw,value,id,label,info,role};
}

export function finish(sim,params,events,{span=112,lead=0,center=null,...extra}={}) {
  const checkpoints=events.map(e=>e.tick);
  const index=t=>events.findLastIndex(e=>e.tick<=t);
  const focus=e=>e.focus??e.site+(e.taps.length?e.taps[0]:e.raw.length/2);
  const move=t=>{
    const i=index(t),e=events[i],next=events[i+1];
    return Math.round(focus(e)+(next?(focus(next)-focus(e))*(t-e.tick)/(next.tick-e.tick):0));
  };
  const regions=t=>{
    const e=events[index(t)];
    return e.tick===t?[...e.taps.map(j=>[e.site+j,1,"data"]),[e.site,e.raw.length,"pulse"]]:[];
  };
  return {pauseAtSamples:400,...sim,...params,events,checkpoints,index,span,lead,center:center||move,regions,end:events.at(-1).tick,...extra};
}

// Invert each instruction on the left, from its known command toward
// decreasing sites. Only the cone used by the player needs to be synthesized.
export function invertCommands(tape,commands){
  for(const [code,width,ticks] of commands.slice().reverse()){
    const cmd=BigInt(code);
    const mask=(1n<<BigInt(2*ticks))-1n;
    let state=cmd,prefix="";
    for(let j=tape.length-1;j>=0;j--){
      let y=state<<1n;
      for(let i=0;i<ticks;i++)y^=(y>>1n)|(y>>2n);
      const bit=Number(y&1n)^tape[j];
      prefix=bit+prefix;
      state=((state<<1n)|BigInt(bit))&mask;
    }
    tape=prefix+[...cmd.toString(2).padStart(width,"0")].reverse().join("");
  }
  return tape;
}
