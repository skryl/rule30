// A single reference source gives the same table for every input word.
// The player filters its rotations using just the receiver's raw changes.
import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {check} from "./readback.mjs";

function reference(width){
  let x=1n;
  const rays=[],cycle=1<<width,rows=[],words=[],changes=[];
  for(let t=1;t<=cycle/2;t++){
    x^=(x<<1n)|(x<<2n);
    if((t&(t-1))===0){
      const diff=1n^x;
      rays.push(1-(diff&-diff).toString(2).length);
    }
  }
  const j=rays.at(-1);
  x=1n<<BigInt(-j);
  for(let t=0;t<cycle;t++){
    rows.push([...x.toString(2)].reverse().join(""));
    words.push(rays.map(r=>Number(x>>BigInt(r-j)&1n)).join(""));
    changes.push(Number(!!(x&3n)));
    x^=(x>>1n)|(x>>2n);
  }
  check(new Set(words).size===cycle&&x===(1n<<BigInt(-j)));
  return {rays,cycle,rows,words,changes,j};
}

function recognize(words,changes,film){
  const solved=[],history=[],n=changes.length;
  let phases=words.map((_,i)=>i);
  for(let t=0;t<=n;t++){
    if(t){
      const step=film[t-1]^film[t];
      phases=phases.filter(i=>changes[(i+t-1)%n]===step);
    }
    check(phases.length);
    const initial=words[phases[0]];
    const known=[...initial].map((b,k)=>{
      if(!phases.every(i=>words[i][k]===b))return "·";
      solved[k]??=t;
      return b;
    }).join("");
    history.push({count:phases.length,known});
  }
  check(phases.length===1);
  return {solved,history,index:phases[0]};
}

export function listen(p){
  if(!/^[01]{2,8}$/.test(p.word))throw Error("Enter two to eight bits, starting with the lowest digit.");
  const {rays,cycle,rows,words,changes,j}=reference(p.word.length);
  const seed=row("0"+p.state+rows[words.indexOf(p.word)],j-2);
  const sim=packedOrbit(seed,cycle,j-384,cycle+384);
  const film=Array.from({length:cycle+1},(_,t)=>sim.cell(t,t+j-1));
  const {solved,history,index}=recognize(words,changes,film);
  check(words[index]===p.word);
  const events=[],put=(...args)=>events.push(point(sim,...args));
  const taps=rays.map(k=>k-j);
  put(0,j,1-j,taps,"In","Load the register",
    "The green cells are the input digits in order from right to left. The decoder can only see the cell immediately to their left, starting at site "+(j-1)+".","Input digits");
  const ticks=new Set([1,...solved,cycle/2,cycle/2+1]);
  for(const t of [...ticks].sort((a,b)=>a-b)){
    if(t>=cycle)continue;
    const {count,known}=history[t];
    const title=count===1?"One word fits":count+" words still fit";
    put(t,t+j-2,5,[1],"Z",title,
      `The receiver ${film[t]===film[t-1]?"stayed the same":"changed"}. `+
      (count===1?`The changes so far identify ${known}. The lab continues through the full cycle.`:
        "A dot in the decoder means at least two remaining words disagree at that digit."),"Receiver Z");
  }
  put(cycle,j+cycle,1-j,taps,"Out","Check the recovered word",
    `The changes at one moving cell identify phase ${index}. The source has returned. Compare its green digits against the independent decoder below.`,"Returned digits");
  check(events[0].value===p.word&&events.at(-1).value===history.at(-1).known);
  return finish(sim,p,events,{span:50,center:t=>j-1+t,listener:{film,history,solved,index,rays,cycle}});
}

export function listenerPanel(s){
  return `<div class="row spread"><h3>Decode one moving cell</h3><span class="scan-status listen-count"></span></div>
    <div class="listen-history" aria-label="Receiver history"></div>
    <div class="duet-line listen-tiles">${s.listener.solved.map((when,k)=>
      '<button data-pass="'+when+'" title="Jump to tick '+when+'"><span>Digit '+k+'</span><b>·</b><small>t '+when+'</small></button>').join("")}</div>
    <small>Each tick compares a new change or repeat against the remaining words. Select a digit to jump to its first certain reading. This decoding runs outside Rule 30.</small>`;
}

export function updateListener(panel,s,t){
  const {film,history}=s.listener,{count,known}=history[t];
  panel.querySelector(".listen-count").textContent=count===1?"1 word left":count+" words left";
  const display=panel.querySelector(".listen-history");
  const base=Math.max(0,t-31);
  display.textContent=(base?"… ":"")+film.slice(base,t+1).join("");
  display.setAttribute("aria-label","Receiver, ticks "+base+" through "+t+" "+film.slice(base,t+1).join(" "));
  panel.querySelectorAll(".listen-tiles button").forEach((button,i)=>{
    button.setAttribute("aria-pressed",String(t===+button.dataset.pass));
    button.classList.toggle("read",known[i]!=="·");
    button.querySelector("b").textContent=known[i];
  });
}
