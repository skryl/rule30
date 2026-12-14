import {row, evolve} from "./engine.mjs";

// A finite view of the same infinite input for any requested number of
// rounds. The two initial marker sites are -2 and -1. The left period is
// indexed outwards, so its cells read ...11100 11100 in increasing order.
export function loop(bits="001", rounds=8, right="0", flips=[]) {
  if (typeof bits!=="string" || !/^[01]{3}$/.test(bits)) throw new Error("Expected R, C and D");
  if (typeof right!=="string" || !/^[01]+$/.test(right)) throw new Error("Expected a binary right period");
  if (!Number.isInteger(rounds) || rounds<0 || rounds>1024) throw new Error("Expected 0–1024 rounds");
  const changes=new Map();
  for (const k of flips) {
    if (!Number.isInteger(k) || k<0 || k>=rounds) throw new Error("Flip outside the requested rounds");
    changes.set(7+3*k,-1-k);
  }
  const seed=row("01"+bits,-2,"00111",right);
  const sim=evolve(seed,6+3*rounds,-rounds-152,150,changes);
  const events=[];
  const sample=(tick,site,phase,round=null)=>{
    events.push({tick,site,phase,round,bit:sim.cell(tick,site),flip:changes.has(tick)});
  };
  sample(3,-1,"NAND");
  sample(6,-2,"select");
  for (let k=0;k<rounds;k++) {
    const t=6+3*k, j=-2-k;
    sample(t+1,j+1,"write",k);
    sample(t+2,j,"reread",k);
    sample(t+3,j-1,"store",k);
  }
  // Skip over a whole round with the checkpoint controls. Single-tick
  // navigation and the diagram still expose the two intermediate samples.
  const checkpoints=Array.from({length:rounds+3},(_,i)=>3*i);
  const at=t=>t===3?events[0]:t>=6?events[t-5]:undefined;
  return {...sim,bits,rounds,right,events,checkpoints,at,
    center:t=>at(t)?.site??(t<3?1:-1),
    regions(t) {
      if (!t) return [[0,3,"pulse"]];
      const e=at(t);
      return e?[[e.site,1,e.phase==="write"?"pulse":"data"]]:[];
    },
  };
}
