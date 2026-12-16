// Rule 110 is the output specification. Only Rule 30 evolves the board.
// Every displayed result comes from an ordinary physical sample.
import {row} from "./engine.mjs";
import {little} from "./halt.mjs";
import {preload} from "./zero-engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {check} from "./readback.mjs";

const range=n=>Array.from({length:n},(_,i)=>i);
const middle=s=>s%2?-(s+1)/2:s/2;
const reference=(a,b,c)=>"01110110"[4*a+2*b+Number(c)];
const commands={scan110:"Direct scan",fold110:"Center outward",twice110:"Two generations",fold2:"Both sides, twice",atlas110:"Two cells together"};

function deck(bits,width,ticks,command){
  let y=0n;
  for(const bit of bits){
    y=y<<BigInt(width)|BigInt(command^Number(bit));
    for(let t=0;t<ticks;t++)y^=y>>1n|y>>2n;
  }
  return preload(ticks*bits.length,little(y,width*bits.length),[0]);
}

function prepare(p){
  const twin=p.mode==="twice110"||p.mode==="fold2",fold=p.mode==="fold110"||p.mode==="fold2",atlas=p.mode==="atlas110";
  const [bits,option]=p.word.split("/"),n=bits.length;
  const wrap=option==="W",trial=option==="X";
  if(!/^[01]{1,32}(?:\/[WX])?$/.test(p.word)||(atlas&&(n!==4||wrap))||
    (trial&&!atlas&&!(twin&&!fold&&bits==="00101")))
    throw Error(atlas?"Use four bits, such as 0111 or 0111/X.":
      "Enter 1 to 32 bits. Add /W to wrap the input."+(twin&&!fold?" Use 00101/X for the intervention.":""));
  const at=i=>wrap?bits[(i%n+n)%n]:bits[i]??"0";
  const origin=Math.floor(n/2);
  let seed,feed,offset=0;
  if(twin){
    offset=fold?4:wrap?4:2;
    feed=fold?range(n*5).map(k=>at(origin+middle(Math.floor(k/5))+k%5-2)).join(""):range(n+offset).map(i=>at(i+2-offset)).join("");
    const tape=deck(feed.slice(1)+"0",21,12,891422);
    seed=row(tape+little(20952^(+feed[0]),15),-tape.length);
  }else{
    feed=atlas?bits+"0":fold?range(3*n+3).map(k=>
      at(origin+middle(Math.floor(k/3))+k%3-1)).join(""):at(-1)+bits+at(n)+"0";
    const packet=feed[2]+"00"+feed[1]+"00"+feed[0];
    const tape=deck(feed.slice(3),24,15,7234849).slice(atlas?12:0);
    seed=row(tape+packet+(atlas?little(1055,11):""),-tape.length);
  }
  return {seed,bits,feed,n,at,origin,twin,fold,atlas,offset,wrap,trial};
}

export function ruleScan(p){
  const setup=prepare(p);
  const {seed,bits,feed,n,at,origin,twin,fold,atlas,offset,wrap,trial}=setup;
  const turns=twin?feed.length:feed.length-3;
  const end=atlas?26:turns*(twin?12:15);
  const edit=!trial?null:twin?[50,-28]:[11,-1];
  const sim=packedOrbit(seed,end,-9*turns-100,100,edit?new Map([edit]):null);
  const events=[],samples=[],first=[],second=[];
  const note=(...a)=>events.push(point(sim,...a));
  const position=i=>fold?i-origin:i;
  const expected=i=>reference(at(i-1),at(i),at(i+1));
  const capture=(k,t,x,i,d)=>{
    const raw=sim.cell(t,x),value=String(raw^(twin?1:0));
    const sample={k,t,x,i,d,raw,value};
    samples.push(sample);
    (d===1?first:second)[i]=sample;
    return sample;
  };
  if(twin){
    for(let k=0;k<turns;k++){
      const j=-9*k,t=12*k,i=fold?origin+middle(Math.floor(k/5)):k-offset;
      if(fold&&k%5!==4){
        if(k===0)note(0,0,15,[0],"Load","Copy the five original neighbors",
          "The center of the first group is position 0. A new group of five supplies each position.","Input");
        continue;
      }
      if(i<0){
        note(t,j,15,[0],"Load "+(k+1),"Fill the 15-cell station",
          "The opening bits establish the neighboring cells. The same ten physical states suffice for every input length.","Input");
        continue;
      }
      const a=capture(k,t+2,j+8,i,1),b=capture(k,t+9,j+8,i,2);
      if(!trial||a.t<=50)check(a.value===expected(i));
      if(!trial)check(b.value===reference(expected(i-1),expected(i),expected(i+1)));
      const here=trial&&t+2===50;
      note(t+2,j+8,1,[0],"G1 · "+position(i),"Decoded G1 at position "+position(i)+" = "+a.value,
        "The physical cell reads "+a.raw+". Both outputs use the opposite bit."+
        (here?" This trial flips that cell immediately after the sample.":" The same site gives the second answer seven ticks later."),"Raw bit");
      note(t+9,j+8,1,[0],"G2 · "+position(i),"Decoded G2 at position "+position(i)+" = "+b.value,
        here?"The earlier change has reversed this output. The remaining cells now follow the edited run.":
        "A finite set of physical states carries information from earlier inputs. This circuit is built specifically for two updates.","Raw bit");
    }
  }else{
    for(let k=0;k<turns;k++){
      const j=-9*k,t=15*k;
      if(fold&&k%3)continue;
      const i=fold?origin+middle(k/3):k;
      const abc=sim.read(t,j,7);
      if(!trial||!k)check(abc[6]+abc[3]+abc[0]===feed.slice(k,k+3));
      note(t,j,7,[6,3,0],"Read "+position(i),"Read the triple for position "+position(i),
        "The three taps are at "+(j+6)+", "+(j+3)+" and "+j+". Read them from right to left as A, B and C.","ABC");
      const a=capture(k,t+11,j-1,i,1);
      if(!trial||!k)check(a.value===reference(...feed.slice(k,k+3)));
      if(atlas&&k===1){
        const answer=String(sim.cell(26,14))+a.value;
        check(answer===String(+first[0].value^Number(trial))+a.value);
        note(26,-10,25,[24,0],"Together","Both cells at tick 26",
          "The first answer has moved east to site 14. The second appears at −10. This example brings two answers together.","Pair");
      }else{
        note(t+11,j-1,1,[0],"Emit "+position(i),"Rule 110 gives "+a.value,
          atlas?"The first answer will return when the next one arrives."+(trial?" This copy flips it after the sample.":""):
          fold?"The next two triples cross a boundary between input groups. Skip their outputs, then read the next group.":
          "The answer is one cell of Rule 30. The next window keeps B and C and accepts a fresh input.","Answer");
      }
    }
  }
  if(!atlas)note(end,-9*turns,twin?15:7,[],"End","End of this scan",
    "The dots filled as Rule 30 produced physical bits. Another generation would need the circuit to process its own answers.","Readout");
  const joint=atlas?String(sim.cell(26,14))+String(sim.cell(26,-10)):null;
  return finish(sim,{...p,flip:false},events,{span:66,siteAxis:true,canFlip:false,
    comparison:samples.at(-1).t,ruleScan:{bits,wrap,trial,twin,fold,atlas,origin,
      samples,first,second,joint,edit}});
}

export function scanPanel(s){
  const {bits,twin,fold,atlas,trial,wrap,first,second,origin}=s.ruleScan;
  const suffix=wrap?"/W":"";
  const jump=(t,label)=>`<button data-pass="${t}">${label}</button>`;
  const pick=(v,label,t=0)=>`<button data-loop-input="${v}" data-loop-at="${t}" aria-pressed="${v===s.word}">${label}</button>`;
  const outputs=(a,i)=>`<div class="rs-line"><span>Gen ${i}</span><div class="rs-bits" data-rs-row="${i}">${a.map(({t,x},k)=>
    `<button type="button" data-pass="${t}" aria-label="Go to generation ${i}, position ${fold?k-origin:k}, tick ${t}, site ${x}">·</button>`).join("")}</div></div>`;
  const presets=atlas?pick("0111","Read 10",26)+pick("0111/X","Flip first",26)+pick("0011","New input"):
    pick("1001110100110101","16 cells")+pick("1011/W","Wrap 1011")+
    (twin&&!fold?pick("00101","Control",57)+pick("00101/X","Flip at 50",57):pick("00010000","Single 1"));
  return `<div class="choice-chart rs-board">
    <div class="row spread"><h3>Rule 110 · ${commands[s.mode]}</h3>
    <span>${trial?"Diagnostic":atlas?"Four inputs":wrap?"Wrap edges":"Zero edges"}</span></div>
    <div class="row">${presets}</div>
    <div class="rs-map" style="--rs-cols:${Math.max(bits.length,1)}">
      <div class="rs-line"><span>Input</span><div class="rs-bits">${[...bits].map((b,i)=>
        `<button type="button" data-rs-in="${i}" data-loop-input="${bits.slice(0,i)+(b^1)+bits.slice(i+1)+suffix}" data-loop-at="0" data-bit="${b}" aria-label="Toggle input ${fold?i-origin:i} from ${b}">${b}</button>`).join("")}</div></div>
      ${outputs(first,1)}${twin?outputs(second,2):""}
    </div>
    <small>Change an input bit, or choose an output cell to jump to its tick.</small>
    <div class="reel-record">
      <div><h3>Last reading</h3><b data-rs-time></b></div>
      <div><span>Rule 30 site</span><b data-rs-site></b></div>
      <div><span>${atlas?"Together at tick 26":twin?"Raw → decoded":"Output"}</span><b data-rs-bit></b></div>
    </div>
    <div class="row">${jump(0,"Start")}${jump(s.ruleScan.samples[0].t,"First bit")}${twin?jump(second[0].t,"Second update"):""}${jump(s.ruleScan.samples.at(-1).t,atlas?"Together":"Last bit")}</div>
    <small>${atlas?"At tick 26, both answers are present on one row. Generalizing the timing to more cells costs very long waits.":
      twin&&fold?"The center is position 0. Each site gives two readings seven ticks apart, then the next pair appears 45 sites west.":
      twin?"One pass produces both generations. The ten-state circuit has no instruction for a third generation.":
      fold?"The middle is position 0. Every third emission supplies the next answer, alternating right and left.":
      "One new bit arrives every 15 ticks. This readout collects samples from different sites and times."}</small>
    ${trial?"<small>One cell was flipped after sampling. Later values are from that altered run.</small>":""}
  </div>`;
}

export function displayScan(panel,s,t){
  const {samples,first,second,atlas,joint}=s.ruleScan;
  const a=samples.findLast(v=>v.t<=t);
  const put=(id,v)=>panel.querySelector("[data-rs-"+id+"]").textContent=v;
  put("time",a?"Tick "+a.t:"Waiting");
  put("site",atlas&&t===26?"14 and −10":a?String(a.x):"—");
  put("bit",atlas?(t===26?joint:"Waiting"):a?(s.ruleScan.twin?a.raw+" → ":"")+a.value:"—");
  for(const line of panel.querySelectorAll("[data-rs-row]")){
    const row=line.dataset.rsRow==="1"?first:second;
    [...line.children].forEach((el,i)=>{
      const sample=row[i],seen=t>=sample.t;
      el.dataset.bit=seen?sample.value:"";
      el.classList.toggle("now",sample===a);
      el.textContent=seen?sample.value:"·";
    });
  }
  for(const el of panel.querySelectorAll("[data-rs-in]"))
    el.classList.toggle("now",Boolean(a&&+el.dataset.rsIn===a.i+Number(atlas)));
}

// The compact monitor follows the same physical samples as the clickable
// readout. Dots are future readings, even if the orbit is already cached.
export function scanMonitor(s,t){
  const visible=row=>row.map(sample=>t<sample.t?"·":sample.value).join("");
  const line=(label,bits)=>`<span>${label}<b>${bits}</b></span>`;
  if(s.ruleStrip){
    const i=s.index(t);
    return line("Input",s.ruleStrip.bits)+(i>1?line("Gen "+(i-1),s.events[i-1].value):"")+
      line("Gen "+i,s.events[i].value)+'<span>Inspect all 16 generations ↓</span>';
  }
  const {bits,first,second,twin,atlas}=s.ruleScan;
  return line("Input",bits)+line(atlas?"Pair":"Gen 1",visible(first))+
    (twin?line("Gen 2",visible(second)):"")+'<span>Inspect individual cells ↓</span>';
}

// A complete bounded Rule 110 strip, independently of the compiled scans.
// The period-38 field is indexed from -1 towards decreasing sites.
const west="00000100110100100100110000010001010000";
const packets=[80,1033,622,1776,282,1520,942,2032];
const packet=abc=>little(packets[parseInt(abc,2)],11);
export function strip110(p){
  if(!/^(?:[01]{3}|001\/[AB])$/.test(p.word))throw Error("Enter three bits, or 001/A or 001/B for a diagnostic flip.");
  const [bits,trial]=p.word.split("/"),end=96;
  const edit=trial?[12,Number(trial==="B")]:null;
  const sim=packedOrbit(row(packet(bits),0,west),end,-164,92,edit?new Map([edit]):null);
  let expected=bits;
  const events=range(1+end/6).map(k=>{
    const j=-4*k,t=6*k;
    const abc=sim.read(t,j+8,3);
    check(abc===expected&&sim.read(t,j,11)===packet(abc));
    const change=trial&&k===2;
    const [a,b,c]=change?(trial==="A"?"011":"101"):abc;
    expected=reference(0,a,b)+reference(a,b,c)+reference(b,c,0);
    return point(sim,t,j,11,[8,9,10],"G"+k,"Generation "+k,
      change?"After this reading, flip "+trial+" at site "+edit[1]+". The next update uses "+a+b+c+".":
      k===0?"The last three green cells are the Rule 110 input. The first eight cells complete the physical code.":
      k===16?"The preview ends here. The same six-tick update continues forever on the periodic field.":
      "The entire eleven-cell code has returned four sites farther west. These three values supply the next update.",
      "ABC");
  });
  return finish(sim,{...p,flip:false},events,{span:51,siteAxis:true,canFlip:false,ruleStrip:{bits,trial,edit}});
}

export function stripPanel(s){
  const {trial}=s.ruleStrip;
  const pick=(value,title)=>`<button data-loop-input="${value}" data-loop-at="${value.includes("/")?18:0}" aria-pressed="${s.word===value}">${title}</button>`;
  return `<div class="choice-chart strip-board">
    <div class="row spread"><h3>Rule 110 · Three cells</h3><span>Zero boundaries · ${trial?"Diagnostic flip "+trial:"Ordinary run"}</span></div>
    <div class="row">${range(8).map(i=>i.toString(2).padStart(3,"0")).map(v=>pick(v,v)).join("")}</div>
    <div class="strip-rows">${s.events.map((e,i)=>`<button data-pass="${e.tick}" data-strip-row="${i}" aria-label="Generation ${i} at tick ${e.tick}">
      <small>G${i}</small><span><b>·</b><b>·</b><b>·</b></span></button>`).join("")}</div>
    <small>Each row holds three live cells. Select a generation to see its full code on the physical grid. A new row appears every six ticks.</small>
    <div class="row">${pick("001","Start at 001")}${pick("001/A","Flip A at 12")}${pick("001/B","Flip B at 12")}</div>
    <small>From 001 the second generation is 111. Change either A or B in a separate run and watch the middle bit in generation 3. It stays out of phase forever.</small>
  </div>`;
}
export function displayStrip(panel,s,t){
  const i=s.index(t);
  for(const [k,b] of panel.querySelectorAll("[data-strip-row]").entries()){
    b.setAttribute("aria-current",k===i?"step":"false");
    if(b.dataset.seen===String(k<=i))continue;
    b.dataset.seen=String(k<=i);
    for(const [j,cell] of b.querySelectorAll("b").entries()){
      cell.dataset.bit=k<=i?s.events[k].value[j]:"";
      cell.textContent=cell.dataset.bit||"·";
    }
  }
}
