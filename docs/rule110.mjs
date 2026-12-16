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
  if(s.ruleWave){
    const {pattern}=s.ruleWave;
    const {site,bits,matched}=s.watchWindow(t);
    return line("Target",pattern)+line("Read",bits)+
      '<span class="watch-hint">'+(matched?"Match":"Amber")+" · site "+site+" · Inspect ↓</span>";
  }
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


// Four logical digits wrap around. Each returned packet has a direct
// bijective code in its last four cells. Decode those cells at the
// current tick, including the two local functions normally read at t+1.
const ringCodes=[28369,7202,20058,11313,28875,2139,21073,16081,61190,41041,50567,40145,61569,48849,56529,34433];
const struck={"0000":"0111","0111":"0000","1011":"1011","1101":"0000","1110":"1110"};
const ringCode=word=>little(ringCodes[parseInt(word,2)],16);
function decodeRing(raw){
  const [p,q,r,s]=raw.slice(12).split("").map(Number);
  return [s,1^p^(q|r),q^(r|s),1^r].join("");
}
export function ring110(p){
  if(!/^[01]{4}(?:\/B)?$/.test(p.word))throw Error("Use four bits, or add /B to change the B contact after tick 11.");
  const [bits,trial]=p.word.split("/"),end=80;
  const edit=trial?[11,7]:null;
  const sim=packedOrbit(row("1"+ringCode(bits),-1,"01011110000110"),end,-156,92,edit?new Map([edit]):null);
  let expected=bits;
  const events=range(17).map(k=>{
    const j=-3*k,t=5*k;
    const e=point(sim,t,j,16,[12,13,14,15],"G"+k,"Generation "+k,"","Decoded ABCD");
    const value=decodeRing(e.raw);
    check(value===expected&&e.raw===ringCode(value));
    e.value=value;
    const wrap=value.at(-1)+value+value[0];
    const next=range(4).map(i=>reference(...wrap.slice(i,i+3))).join("");
    expected=trial&&k===2?struck[value]:next;
    e.info=trial&&k===2?"After tick 11 the diagnostic run flips site 7, the B contact. Four more ticks regenerate a complete code.":
      k===0?"Read the last four green cells as one code for ABCD. A and D are neighbors on the ring.":
      k===16?"The preview stops here. On the repeating background this four-cell ring runs forever.":
      "The packet moved three sites west. Its last four cells encode "+value+". All sixteen physical cells have regenerated.";
    return e;
  });
  return finish(sim,{...p,flip:false},events,{span:56,siteAxis:true,canFlip:false,ruleStrip:{bits,trial,edit,ring:true}});
}


export function stripPanel(s){
  const {trial,bits,ring}=s.ruleStrip,n=bits.length;
  const pick=(value,title,t=0)=>`<button data-loop-input="${value}" data-loop-at="${t}" aria-pressed="${s.word===value}">${title}</button>`;
  const extra=ring?`<small>The highlighted four cells encode a whole ring. Every five ticks the code shifts three places west. Select a generation to inspect its encoding.</small>
    <div class="row">${pick("0000","All zero",15)}${pick("0000/B","Flip B at 11",15)}${bits==="0000"?"":pick(bits+(trial?"":"/B"),trial?"Remove flip":"Try flip on "+bits,15)}</div>
    <small>On 0000 a single flip at site 7 after tick 11 starts a repeating 0111 ↔ 1101 cycle. This diagnostic changes one cell during the run.</small>`:
    `<small>Each row holds three live cells. Select a generation to see its full code on the physical grid. A new row appears every six ticks.</small>
    <div class="row">${pick("001","Start at 001")}${pick("001/A","Flip A at 12",18)}${pick("001/B","Flip B at 12",18)}</div>
    <small>From 001 the second generation is 111. Change either A or B in a separate run and watch the middle bit in generation 3. It stays out of phase forever.</small>`;
  return `<div class="choice-chart strip-board">
    <div class="row spread"><h3>Rule 110 · ${ring?"Four cells":"Three cells"}</h3><span>${ring?"Periodic ring":"Zero boundaries"} · ${trial?"Diagnostic flip "+trial:"Ordinary run"}</span></div>
    <div class="row">${range(2**n).map(i=>i.toString(2).padStart(n,"0")).map(v=>pick(v,v)).join("")}</div>
    ${ring?'<div class="ring-code" data-ring-code></div>':""}
    <div class="strip-rows">${s.events.map((e,i)=>`<button data-pass="${e.tick}" data-strip-row="${i}" aria-label="Generation ${i} at tick ${e.tick}">
      <small>G${i}</small><span>${"<b>·</b>".repeat(n)}</span></button>`).join("")}</div>
    ${extra}
  </div>`;
}

export function displayStrip(panel,s,t){
  const i=s.index(t);
  if(s.ruleStrip.ring){
    const e=s.events[i];
    panel.querySelector("[data-ring-code]").textContent="Sites "+(e.site+12)+"…"+(e.site+15)+" · "+e.raw.slice(12)+" → ABCD "+e.value;
  }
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

// The program supplies only command words. Each station below is read
// back from the same Rule 30 orbit, including the live ninth cell in Bell.
const onWire=abc=>little(128*abc[0]+32*abc[1]+16*abc[2],8);
export function wave110(p){
  const bell=p.mode==="bell110";
  if(bell&&!/^(?:111|001|000|010)(?:\/[12])?$/.test(p.word))
    throw Error("Start with 111, 001, 010 or 000. Use /1 or /2 for a separate enable flip.");
  if(!bell&&!/^[01]{1,24}$/.test(p.word))throw Error("Choose 1 to 24 commands. Use 0 for ordinary and 1 for enabled.");
  const [bits,trial]=p.word.split("/"),start=bell?bits:"111",laps=bell?8:bits.length;
  const period=bell?39:18,stride=bell?18:9,end=laps*period;
  const edit=trial?(trial==="1"?[17,-1]:[56,-19]):null;
  let width=0,state=0n;
  function send(command,w,ticks){
    width+=w;
    state=(state<<BigInt(w))|BigInt(command);
    for(let i=0;i<ticks;i++)state^=state>>1n|state>>2n;
  }
  for(let k=0;k<laps;k++){
    if(bell){send(58916353,26,17);send(1048514347,31,22);}
    else send(bits[k]==="1"?5244898:8080241,27,18);
  }
  const tape=preload(end,little(state,width),[0]);
  const sim=packedOrbit(row(tape+onWire(start),-width),end,-stride*laps-130,140,edit?new Map([edit]):null);
  const turns=[],events=[],hits=[];
  let expected=start;
  for(let k=0;k<=laps;k++){
    const t=period*k,j=-stride*k;
    const first=point(sim,t,j,8,[7,5,4],"L"+k,"Lap "+k,"","ABC");
    check(first.raw===onWire(expected)&&first.value===expected);
    events.push(first);
    if(k===laps){
      first.info="End of the preview. All three green cells came from the previous instruction.";
      break;
    }
    let input=first,enable=Number(bits[k]);
    if(bell){
      first.info="The sender computes the next packet and a separate enable bit. Both travel nine cells west to the receiver.";
      input=point(sim,t+17,j-9,9,[7,5,4],"R"+k,"Receiver "+k,"","ABC");
      events.push(input);
      check(input.value===({"111":"000","001":"000","010":"111","000":"001"})[first.value]);
      check(input.raw.slice(0,8)===onWire(input.value));
      const wire=+input.raw[8],flip=edit?.[0]===input.tick;
      enable=wire^Number(flip);
      input.info="Site "+(j-1)+" carries "+wire+". "+(flip?"The diagnostic flip changes it to "+enable+" after this tick. ":
        "The ninth bit was produced by Rule 30. ")+(input.value==="000"?"With a blank packet it selects the next state.":"For this packet both enable settings agree.");
    }else first.info=enable?"A 1 on the program tape enables a break. It takes effect only on 000.":
      "The ordinary instruction makes three new bits. Its C output is Rule 110 of the three current bits.";
    const fire=input.value==="000"&&enable===1;
    if(fire)hits.push(input.tick);
    expected=(enable?[58,42,111]:[42,59,110]).map(f=>f>>parseInt(input.value,2)&1).join("");
    turns.push({input,enable,fire});
  }
  // Start a new fixed-column observation at every tick. An alarm becomes
  // visible only after the last reading of the complete window.
  const pattern=bell?"000000":"0000010";
  const column=t=>bell?1-Math.floor(6*t/13):-Math.floor(t/2);
  const traces=range(end-pattern.length+2).map(t=>
    range(pattern.length).map(i=>sim.cell(t+i,column(t))).join(""));
  const marks=traces.flatMap((v,t)=>v===pattern?[t]:[]);
  if(!edit)check(marks.join(",")===hits.join(","));
  return finish(sim,{...p,flip:false},events,{span:61,siteAxis:true,canFlip:false,
    watchWindow(t){
      const offset=t-pattern.length+1,first=Math.max(0,offset);
      const bits=offset<0?traces[0].slice(0,t+1)+"·".repeat(-offset):traces[first];
      return {site:column(first),first,bits,matched:bits===pattern};
    },
    ruleWave:{bell,trial,period,turns,pattern,marks}});
}

export function wavePanel(s){
  const {bell,trial,turns,pattern}=s.ruleWave;
  const pick=(word,label,t)=>`<button data-loop-input="${word}" data-loop-at="${t}" aria-pressed="${s.word===word}">${label}</button>`;
  const inputs=bell?[["111","First packet",17],["001","Other phase",17],["111/1","Flip at 17",39],["111/2","Flip at 56",78]]:
    [["000000000000","No enable",108],["000001000000","Meet 000",96],["100000000000","Meet 111",108]];
  return `<div class="choice-chart wave-board">
    <div class="row spread"><h3>${bell?"Generated enable":"Programmed enable"}</h3><span>${trial?"Diagnostic flip":"Ordinary run"}</span></div>
    <div class="row">${inputs.map(args=>pick(...args)).join("")}</div>
    <p>${bell?"Compare the packets at ticks 17 and 56 from 111. Both are blank. The extra cell D decides which answer the receiver sends back.":
      "Enable a turn with 1. A blank packet changes the rhythm only when it meets that instruction. Select a turn to see its input."}</p>
    <div class="wave-strip">${turns.map(({input},k)=>`<button data-pass="${input.tick}" data-turn="${k}" aria-label="Receiver at tick ${input.tick}">
      <small>t ${input.tick}</small><b>···</b><span>${bell?"D":"E"} ·</span><strong>···</strong></button>`).join("")}</div>
    <small>Top to bottom · ABC input, ${bell?(trial?"D after any flip":"computed D"):"enable E"}, next ABC. An amber answer marks a missing high on the middle wire.</small>
    <div class="wave-watch">
      <div>Watch for <b>${pattern}</b><small data-watch-site></small></div>
      <div>Latest reading <b data-watch-value></b><small>One column per test</small></div>
      <div>Match starts <b data-watch-hits></b><small>Completed tests only</small></div>
    </div>
    <small>Each tick starts a ${pattern.length}-tick test at site ${bell?"1 − ⌊6t / 13⌋":"−⌊t / 2⌋"}. The starting site moves. Each test stays in its own column.</small>
  </div>`;
}

export function displayWave(panel,s,t){
  const {bell,turns,period,marks,pattern}=s.ruleWave;
  const {site,bits,matched}=s.watchWindow(t);
  const start=t-pattern.length+1;
  panel.querySelector("[data-watch-site]").textContent=start<0?"Collecting samples":"Site "+site+" · t "+start+"–"+t;
  const value=panel.querySelector("[data-watch-value]");
  value.textContent=bits;
  value.classList.toggle("matched",matched);
  panel.querySelector("[data-watch-hits]").textContent=marks.filter(u=>u<=start).join(", ")||"—";
  const stage=s.index(t);
  if(panel.dataset.stage===String(stage))return;
  panel.dataset.stage=stage;
  for(const [k,b] of panel.querySelectorAll("[data-turn]").entries()){
    const {input,enable,fire}=turns[k];
    const ready=t>=input.tick,done=t>=(k+1)*period;
    b.setAttribute("aria-current",ready&&!done?"step":"false");
    b.querySelector("b").textContent=ready?input.value:"···";
    b.querySelector("span").textContent=(bell?"D ":"E ")+(ready?enable:"·");
    b.querySelector("strong").textContent=done?s.events[(k+1)*(bell?2:1)].value:"···";
    b.classList.toggle("miss",done&&fire);
  }
}
