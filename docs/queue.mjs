import {row, evolve} from "./engine.mjs";

// Only offer the perturbations included in the fixture's proof.
export function branches(p, input) {
  if (!/^[01]+$/.test(input) || input.length!==p.n+1) return [];
  if (input.slice(1)==="1".repeat(p.n)) return [0,1,2,3];
  const state=parseInt([...input].reverse().join(""),2);
  return state >= (2<<p.n)-p.write_tests ? [0,1] : [0];
}

const update = word => word.slice(1) + Number(!word.startsWith("11"));

export function queue(p, input, flags=0) {
  if (!branches(p,input).includes(flags)) throw new Error("Unknown queue experiment");
  const {n, gap, stride, steps} = p;
  const horizon = stride * steps;
  const end = horizon + stride;
  const separation = p.second ? 2*end + n*gap + 2 : 0;
  const fill = strip => {
    let i=0;
    return strip.replaceAll("x",()=>input[i++]);
  };
  const data = fill(p.patch).padEnd(separation,"0") + (p.second?fill(p.second):"");
  const sites = Array.from({length:n+1},(_,j)=>j*gap);
  const flips = new Map();
  if (flags&1) flips.set(stride,n*gap);
  if (flags&2) flips.set(n*stride,gap);
  const sim = evolve(row(data,-horizon),end,-140,separation+n*gap+140,flips);

  // Observations and the queue model are independent. In particular the
  // reference below is never used as a boundary condition or a cell value.
  const checkpoints=Array.from({length:steps+2},(_,k)=>k*stride);
  let expected=input;
  const events=checkpoints.map((tick,step)=>{
    const at=offset=>sites.map(i=>sim.cell(tick,i+offset)).join("");
    const raw=at(0), second=separation?at(separation):"";
    const observed=second?[...raw].map((c,i)=>c^second[i]).join(""):raw;
    const site=flips.get(tick);
    const result={step,tick,raw,second,observed,expected,flip_site:site??null};
    if(site!==undefined) {
      const j=site/gap;
      expected=expected.slice(0,j)+(1-expected[j])+expected.slice(j+1);
    }
    expected=update(expected);
    return result;
  });
  return {...sim,p,input,flags,horizon,separation,checkpoints,events,sites,
    span:Math.max(101,n*gap+25),strip:0,
    center(){return n*gap/2+this.strip*separation;},
    regions(){return sites.map((x,i)=>[x+this.strip*separation,1,i?"data":"pulse"]);},
  };
}
