// Stream the paired rows into the external reader. The browser offers
// two small tables, (1, ε) and (0, ε), with the one-letter input 1.
// Both use the first width trial. Only the UI keeps a history for scrubbing.
import {row} from "./engine.mjs";
import {rayOrbit} from "./ray.mjs";
import {check} from "./readback.mjs";
import {point,finish} from "./program-trace.mjs";

const P=256, unit=P/2;
function install(b){
  const header=row("1"+b+"1001");
  const t=7*P+1;
  const x=rayOrbit(header,t,undefined,-2*t);
  return row(x.read(t,-t,2*t+6),-2*t);
}

// Count through the first one, then repeat using the *next* row alone
// and the two leading bits. A downward step at zero records underflow.
function compare(sim,t,c,writing){
  const far=sim.cell(t,t-1),near=sim.cell(t,t-2);
  let record=false,gap=0;
  for(let j=-3;;j--){
    if(c)c--; else record=true;
    gap++;
    if(sim.cell(t,t+j))break;
  }
  if(!(record&&writing)){
    let a=far,b=near,restored=0;
    for(let j=-3;;j--){
      const value=sim.cell(t+1,t+1+j)^(b|a);
      a=b;b=value;
      c++; restored++;
      if(b)break;
    }
    check(restored===gap);
  }
  return {c,record,gap};
}

function trial(sim,t,c,b){
  // The framed input ends at the leftmost one. With zero tails
  // that cell always advances one site west per physical tick.
  const last=sim.seed.start-2*t;
  let far=sim.cell(t,t-1),near=sim.cell(t,t-2);
  for(let j=-3;j>=last;j--)c-=2*b;
  check(c>=0&&sim.cell(t,t+last)===1);
  for(let j=-3;j>=last;j--){
    const v=sim.cell(t+1,t+1+j)^(near|far);
    far=near;near=v;
    c+=2*b;
  }
  check(near===1);
  return c-64;
}

export function reader(p){
  if(!/^[01]$/.test(p.word))throw Error("Enter the first instruction’s output, 1 or 0.");
  const bit=p.word,body=bit==="1"?6:4;
  const sim=rayOrbit(install(bit),129281,undefined,-8704);
  const history=[],events=[],log=[];
  let c=0,mode="wait",phase=0,seven=0,second=false,gap=0;
  const show=(t,site,len,id,label,info,tag)=>events.push(
    point(sim,t,site,len,[0],id,label,info,tag));
  show(0,0,6,"In","Initial queue 1",
    "The first instruction writes "+bit+" on a one. The second is marked. Each row streams from the moving edge toward the leftmost one. The first 256 ticks set the pace.","Right edge");
  for(let t=P;t<sim.end;t+=2){
    const active=t%P===0;
    let step="",label="",info="",id="";
    if(mode==="grow"){
      c=trial(sim,t,c,body);
      phase=1;mode="wait";step="countdown";id="Size";
      label="Measure the row width";
      info="The reader compares twice the encoded entry times the width against its counter. The first scale works for this small program. Subtract 64 now, then 32 per pair.";
    }else if(!active){
      if(mode==="wait")c=Math.max(0,c-32);
    }else{
      if(mode==="read")seven=(seven+1)%7;
      const one=mode==="read"&&!second&&seven===1;
      const test=compare(sim,t,c,one&&!phase);
      c=test.c;gap=test.gap;
      if(mode==="wait"){
        if(test.record){
          step="opening";id=phase?"Next":"Gap";mode="read";
          label=phase?"The new queue opens":"Load the first gap";
          info="Scan from site "+(t-3)+" to the left. The first one ends a gap of "+gap+
            " cells. The second row of this pair restores the count. Now watch for a longer gap.";
        }else c=Math.max(0,c-32);
      }else if(test.record){
        if(second){
          second=false;
          if(seven===1){
            step="0";id="Zero";label="A zero at the marked slot";phase=0;
            info="The two increases came at residues 2 and 1. The symbol is zero, so the reader keeps looking. The next instruction is the first again.";
          }else{
            check(seven===4);
            step="empty";mode="dead";id="End";label="Second increase at four";
            info="Together the two increases identify an empty queue. This run never reached a one in the marked slot.";
          }
        }else if(one){
          step="1";id=phase?"Mark":"Pop";
          if(phase){
            mode="hit";label="A one at the marked slot";
            info="The gap sets a record at residue 1. This identifies a one. Only the external reader knows that it belongs to the marked instruction.";
          }else{
            mode="grow";label="A record at residue one";
            c+=32*unit*body*8;
            info="The initial symbol is one. The first instruction appends "+bit+
              ". Now the reader loads "+c.toLocaleString("en-US")+" to time the write. The cells keep evolving on their own.";
          }
        }else{
          check(seven===2);
          step="second";second=true;id="Two";label="Another increase is needed";
          info="The first gap record came at residue 2. Count pulses modulo seven from here. A new record at residue 1 means zero. At 4 it means empty.";
        }
        seven=0;
      }
    }
    if(step){
      log.push({tick:t,step,count:c});
      if(step==="countdown")show(t,sim.seed.start-t,9,id,label,info,"Left edge");
      else show(t,t-2-gap,gap,id,label,info,"Gap end");
    }
    history.push({c,gap,phase,seven,mode,second});
    if(mode==="hit"||mode==="dead"){
      show(t+1,t-2,3,"Out",mode==="hit"?"Reader signals a mark":"Reader stops silently",
        "The second row completes the pair. The highlighted cells show the start of the stream. The verdict comes from the reader’s count, phase and gap history.","Pair ends");
      break;
    }
  }
  check(mode==="hit"||mode==="dead");
  const readerAt=t=>t<=P?{mode:"setup",c:0,phase:0,gap:0,seven:0}:
    history[Math.min(history.length-1,Math.floor((t-P-1)/2))];
  return finish(sim,{...p,flip:false},events,{span:100,readerAt,
    signal:{mode,log},canFlip:false});
}

const formatCount=new Intl.NumberFormat("en-US");
export function readerPanel(){
  return `<div class="row spread"><h3>External reader</h3><span class="scan-status" data-reader-mode></span></div>
    <dl class="counter-panel">
      <div><dt>Counter</dt><dd data-count></dd></div>
      <div><dt>Last gap</dt><dd data-gap></dd></div>
      <div><dt>Slot</dt><dd data-phase></dd></div>
      <div><dt>Pulse mod 7</dt><dd data-residue></dd></div>
    </dl>
    <p class="reader-status" data-reader-status></p>
    <small>Values update after both rows of a pair. The reader can count without limit. The cells receive no input from it.</small>`;
}

const feedback={
  setup:["Set up","Skip the 256 header ticks, then pair consecutive rows."],
  wait:["Wait","Subtract 32 per pair until the next opening."],
  read:["Read","Compare the next gap to the counter on each clock pulse."],
  grow:["Size the write","Check the length of the row before starting the countdown."],
  hit:["Marked","The second instruction read one. This verdict uses the reader’s memory."],
  dead:["Empty","The queue ran out before a mark. The reader stays silent."]
};
export function displayReader(panel,s,t){
  const {mode,c,gap,phase,seven,second}=s.readerAt(t);
  panel.querySelector("[data-count]").textContent=formatCount.format(c);
  panel.querySelector("[data-gap]").textContent=gap||"—";
  panel.querySelector("[data-phase]").textContent=phase;
  panel.querySelector("[data-residue]").textContent=mode==="read"?seven:"—";
  panel.querySelector("[data-reader-mode]").textContent=feedback[mode][0];
  panel.querySelector("[data-reader-status]").textContent=second?
    "At the next record, residue 1 means zero and residue 4 means empty.":feedback[mode][1];
}

// Short illustration of the obstruction from Abacus. The full compiler
// has much longer tapes. Both illustrated inputs use (10, ε).
export function alias(p){
  if(!["01","10"].includes(p.word))throw Error("Try 01 for a mark or 10 for a loop.");
  const accepts=p.word==="01",clock=16384,origin=accepts?53:39;
  const end=(64-origin)*clock,stamp=clock*origin+1;
  const seed=rayOrbit(row("111001000001"),stamp).read(stamp,stamp-512,524);
  const sim=rayOrbit(row(seed,-512),end);
  const measure=(t,id,label,detail)=>point(sim,t,t-33,6,[5,2,0],id,label,detail,"Taps 4–6");
  const events=[
    measure(0,"In","Start with "+p.word,"Both runs use the same two instructions. Only a one in the second slot would mark."),
    measure(clock,"Pop",accepts?"Pop zero, leaving 1":"Pop one, appending 10",
      accepts?"There is just one bit left. It reaches the marked slot at the next opening.":
        "The next queue is 010. The marked slot will skip zero, returning to 10. This repeats forever."),
    measure(end-clock,"Wait","Approach the candidate",
      "The moving clock approaches age 64. Look at three cells, 28, 31 and 33 sites behind the clock. Read them from right to left."),
    measure(end,"64",accepts?"A genuine last one":"A false positive",
      "The taps say 001 on both runs. "+(accepts?"Only on 01 is the singleton at the marked instruction.":
      "On 10 this is an intermediate row. A detector that relied on the three taps would report a halt here."))
  ];
  check(events.at(-1).value==="001");
  const steps=events.slice(1).map((e,i)=>({t:events[i].tick,after:e.tick,
    tag:e.id,reads:[[e.tick,e.label]],result:e.value}));
  return finish(sim,{...p,flip:false},events,{span:100,canFlip:false,signal:{accepts,origin},
    schedule:["Same taps, different outcomes",steps,
      "Age 64 is a shared point of the moving clock. Each input starts at a different age."]});
}
