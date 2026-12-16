// Physical clock experiments. The full initial state goes through the
// same packed Rule 30 kernel as the circuits already on the bench.
import {row} from "./engine.mjs";
import {columns} from "./halt-lines.mjs";
import {little} from "./halt.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {check} from "./readback.mjs";

const phase11=z=>(z>>>11|(z&2047)<<2);
const left=columns(13,phase11(0x13d6),phase11(0x1290),533);
const right=[...left].reverse().join("");
const range=n=>Array.from({length:n},(_,i)=>i);
const final=(text,needle)=>text.includes(needle)?text.indexOf(needle)+needle.length-1:null;
const buttons=(pairs,k)=>pairs.map(([t,title])=>`<button ${k}="${t}">${title}</button>`).join("");
const name=a=>a||"ε";

function log(p,seed,end,lo,hi,changes,listen){
  const sim=packedOrbit(seed,end,lo,hi,changes,listen,true),events=[];
  const note=(...args)=>events.push(point(sim,...args));
  const bit=(t,i)=>sim.cell(t,i)^Number(changes?.get(t)===i);
  const channel=i=>range(end+1).map(t=>(sim.traceWords[t]>>>(i-listen)&1)^Number(changes?.get(t)===i)).join("");
  const done=(field,comparison)=>finish(sim,{...p,flip:false},events,{
    span:78,siteAxis:true,canFlip:false,comparison,field});
  return {sim,note,bit,channel,done};
}

// Physical tape readings in Link's boot sequence. These annotations
// never enter the test for 1001 at the fixed receiver.
function tape(x,k){
  const slot=(v,b)=>v?String(b):"";
  switch(k){
    case 0:return ""+x(6)+x(10)+x(11);
    case 1:return ""+x(9)+x(8)+slot(!x(7),x(6));
    case 2:return ""+x(3)+slot(x(6),x(9))+slot(!x(10),x(4));
    case 3:return slot(!x(7),x(1))+slot(x(11),x(2))+x(1)+x(2);
    case 4:return ""+(1-x(10))+slot(x(8),x(1))+slot(x(10),x(2))+slot(!x(12),1-x(6));
    case 5:return ""+(1-x(7))+slot(x(7),x(2))+slot(x(10),x(5));
    case 6:return ""+(1-x(6))+x(10)+slot(!x(10),x(1));
    case 7:return slot(x(9),x(5))+String(1-x(5));
    case 8:case 11:return x(-3)?"":x(6)?"1":"01";
    case 9:return x(1)?"1":"01";
    case 10:return String(x(-2));
  }
}

export function linkRun(p){
  if(!/^[01]{2}1(?:\/[234])?$/.test(p.word)&&!/^111\/[ABD]$/.test(p.word))
    throw Error("Use 001, 011, 101 or 111. Add /2 through /4 for distance. Try 111/A, 111/B or 111/D for a diagnostic.");
  const [bits,opt=""]=p.word.split("/"),n=+opt||1,d=533*n,send=bits==="111";
  const veto=opt==="A"||opt==="B",delay=opt==="D",active=send&&!veto;
  const seed=row(little(0x5bc56|(+bits[0]<<5)|(+bits[1]<<9),19),d+1,left);
  const tip=1677*n+8,stop=tip+13+(delay?13:0);
  const flips=veto?new Map([[2,d+(opt==="A"?6:10)]]):delay?new Map([[tip,2]]):null;
  const {sim,note,bit,channel,done}=log(p,seed,stop+13,-170,d+170,flips,-3);
  const signal=channel(-3),alarm=final(signal,"1001");
  check(alarm===(active?stop:null));
  const commands=[],series=[],app=["0","1","01"];
  const dates=[0,1,2,3,4,5,6,7,8,13,20,21];
  let w=bits;
  for(const [k,t] of dates.entries()){
    if(veto&&k>2)break;
    const actual=tape(i=>bit(t,d+i),k);
    if(!veto||k<2)check(actual===w);
    commands.push([t,name(actual)]);
    const written=w[0]==="1"?app[k%3]:"";
    const taps=k===0?[9,13,14]:k===2?[9,13]:k===11?[0]:[9];
    note(t,d-3,19,taps,k===11?"Local":"Step "+k,k===2&&veto?"Change one generated slot":"Tape "+name(actual),
      veto&&k===2?"The highlighted row is sampled before the one-cell change. From here this is a diagnostic, so the ordinary tape display stops.":
      k===11?"Site "+(d-3)+" reports the local result. Now follow the signal across the stations.":
      "Delete the head. "+(written?"Append "+written+".":"Append nothing.")+
        (k===2?" The two generated slots are at offsets +6 and +10.":""),"Source");
    w=w.slice(1)+written;
  }
  for(const j of range(13*n-1)){
    const t=142+129*j,x=d-41*(j+1);
    const on=sim.read(t,x+1,16)===little(0xadb,16);
    check(on===active);
    if(on)series.push([t,x]);
    if(!j||j===Math.floor(13*n/2)||j===13*n-2)note(t,x+1,16,range(16),"Relay "+(j+1),
      on?"Packet at "+x:"No packet at "+x,
      "Check the same sixteen cells relative to each station. A packet travels 41 sites west every 129 ticks.","Packet");
  }
  const received=[];
  for(let t=8;t<=stop;t+=13){
    received.push([t,bit(t,-3)?"ε":bit(t,2)?"01":"1"]);
    if(t<stop)received.push([t+5,bit(t+5,1)?"1":"01"],[t+12,String(bit(t+12,-2))]);
  }
  check(received.at(-1)[1]===(active?"ε":"1"));
  note(tip,2,1,[0],"Arrival",delay?"Hold the request for one lap":active?"The request reaches site 2":"The input stays low",
    delay?"Lower site 2 just once after this sample. The next lap runs normally.":"This one cell forecasts the receiver’s result thirteen ticks in advance.","Site 2");
  if(delay)note(tip+13,2,1,[0],"Retry","Site 2 rises again",
    "The thirteen-tick delay needs no second intervention.","Site 2");
  note(stop-8,0,2,[0,1],"Port",active?"The entrance reads 01":"No contact",
    "The receiver reads these same sites on every lap.","Sites 0, 1");
  note(stop,-3,1,[0],"Clock",active?"The first 1001 ends":"The clock keeps running",
    "Compare four successive readings of one cell. No knowledge of the travel time enters this test.","Site −3");
  note(stop+13,-3,1,[0],"End","One further lap",
    "Only four inputs are covered. Distance increases flight time, while the sender decides early.","Site −3");
  return done({title:"Two generated slots",signal,alarm,listen:-3,needle:"1001",trial:veto||delay,
    picks:[["001","001"],["011","011"],["101","101"],["111","111"],["111/2","Twice as far"]],
    tests:[["111/A","Veto +6"],["111/B","Veto +10"],["111/D","Delay one lap"]],
    jumps:[[2,"Slots"],[21,"Source"],[142,"Packet"],[tip,"Arrival"],[stop,"Clock"]],
    rows:[["Sender tape",commands],["Last relay",series],["Receiver tape",received]],
    footer:"The program cycles through 0, 1 and 01. The detector sees the distant copy of the decision."},stop);
}

export function pollRun(p){
  if(!/^(?:[01]{3}){1,6}$/.test(p.word))throw Error("Enter one to six groups of three bits, such as 000011 or 100111.");
  const groups=p.word.match(/.../g),first=groups.findIndex(g=>g!=="000"),i=Math.max(0,first);
  const on=groups[i].split("1").length>=3,sites=[24,30,41];
  const patch=[...right.repeat(groups.length)];
  [...p.word].forEach((v,j)=>{
    const r=Math.floor(j/3)*533+sites[j%3]-1;
    patch[r]=String(+patch[r]^+v);
  });
  const d=i*533,arrive=156+1677*i,target=arrive+61;
  const end=Math.max(352,1677*(groups.length-1)+320);
  const {sim,note,bit,channel,done}=log(p,row(patch.join(""),1,left,right),end,-195,533*groups.length,null,-26);
  const signal=channel(-26),alarm=final(signal,"00");
  const local=final(channel(-11),"00100");
  check(alarm===(on?target:null)&&local===(on?arrive+20:null));
  const turns=[];
  for(let t=0;t<=end;){
    const pair=bit(t,-7),tape=bit(t,-11)?String(bit(t,-6))+(pair?String(bit(t,-2)):""):"";
    turns.push([t,name(tape)]);
    if(!tape)break;
    t+=pair?6:7;
  }
  const pins=sites.map(x=>bit(0,d+x)).join("");
  note(0,d+24,18,[0,6,17],"Flips","Starting cells · "+pins,
    "The undisturbed cells read 110. Your bits tell which cells to invert. The first occupied group is decisive.","Three sites");
  note(156,d,2,[0,1],"Vote",on?"Two copies are enough":first<0?"No changes":"One flip blocks the suffix",
    "Any two or three flips give the same first 01. A single flip eventually locks this entrance even if a later group requests a stop.","Entrance");
  if(i>0)note(285,d-40,16,range(16),"First hop",on?"The same packet returns":"The path is quiet",
    "At the first western station the four positive cases agree on all sixteen bits.","Packet");
  if(i>0)note(arrive,0,2,[0,1],"Port",on?"The request arrives":"The receiver stays occupied",
    "The separation changes when a packet can arrive. The receiver never consults this distance.","Port");
  note(arrive+7,-7,6,[0,1,5],"Pair",on?"Stored 10":"Stored 11",
    "The second bit of the pair is the next head.","Pair");
  note(arrive+20,-11,1,[0],"Queue",on?"The queue first empties":"The queue returns to 11",
    "The first 00100 ends here on a release. Watch a second alarm on site −26.","Site −11");
  note(target,-26,1,[0],"Alarm",on?"First double low":"High on time",
    "The fixed detector watches for two lows in succession.","Site −26");
  if(!i)note(285,-40,16,range(16),"Repeat",on?"A clean packet reaches −41":"No packet at −41",
    "The first western station receives exactly the same sixteen bits in every positive case.","Packet");
  check((sim.read(285,d-40,16)===little(0xadb,16))===on);
  note(end,-26,1,[0],"End",on?"The alarm has fired":"The clock stays live",
    "One error in a repeated bit is tolerable here. An accidental earlier flip can still block a later request.","Site −26");
  return done({title:"Three flips on a clock",signal,alarm,listen:-26,needle:"00",
    picks:sites.map((x,j)=>{const k=3*i+j;return [p.word.slice(0,k)+(+p.word[k]^1)+p.word.slice(k+1),`Flip ${d+x}`]}),
    tests:[["000","Unchanged"],["111","Send"],["000011","Farther"],["100011","Block it"]],
    jumps:[[0,"Cells"],[156,"Vote"],[arrive+7,"Pair"],[arrive+20,"Queue"],[target,"Alarm"]],
    rows:[["Toggle masks",[[0,groups.join(" · ")]]],["Raw cells",[[0,pins]]],["Queue",turns]],
    footer:"One flip at an earlier address can silence a valid request. The signal here is set at initialization."},target);
}

const loop=columns(26,0x266bffe,1<<24,4047+2444);
const quiet=0x1489664fdff572d92925dfcf089f4771700a8c24bfen;
const loud=quiet^(1n<<164n);
export function rivetRun(p){
  if(!/^(?:mute|loud|loud\/X|[01]{1,192})$/.test(p.word))
    throw Error("Use mute, loud or loud/X, or enter 1 to 192 literal bits.");
  const w=p.word,trial=w==="loud/X",custom=/^[01]/.test(w);
  const data=custom?w:little(w==="mute"?quiet:loud,169).slice(1);
  const seed=row([...loop.slice(0,4047)].reverse().join("")+"0"+data,-4046,loop.slice(4047));
  const end=780;
  const {bit,note,channel,done}=log(p,seed,end,-176,355,trial?new Map([[644,3]]):null,-4);
  const signal=channel(0),beats=[],contacts=[],A=channel(-3),B=channel(-2);
  const alarm=range(end+1).find(t=>A[t]+B[t]+signal[t]==="000")??null;
  if(!custom&&!trial)check(alarm===(w==="mute"?null:649));
  note(0,custom?2:165,custom?Math.min(16,data.length):1,[0],"Load",custom?"Copy a literal word":"The single changing cell",
    custom?"All bits begin at site 2. Everything west of the input stays fixed.":"The two examples differ only at site 165. Every other initial cell agrees.","Input");
  for(let j=0;26*j+25<=end;j++){
    const t=26*j+20,ab=String(bit(t,1))+bit(t,3),high=ab==="01",m=t+5;
    check(+signal[m]===+high);
    contacts.push([t,ab]);beats.push([m,high?"High":"Low"]);
    if(j<2||j===23||j===24||!high){
      note(t,1,3,[0,2],"Test "+(j+1),trial&&j===24?"Raise site 3 after this sample":"Generated pair "+ab,
        "Only 01 preserves the next high. This pair comes from the evolving eastern row at sites 1 and 3.","A · B");
      note(m,-3,4,[0,1,3],"Beat",high?"Check passes":"The clock breaks",
        "A simultaneous low at −3, −2 and 0 reports the first lost high. There is no need to count ticks.","Three sites");
    }
    if(!high){check(alarm===m);break;}
  }
  const last=contacts.at(-1)[0];
  note(end,0,1,[0],"End",alarm?"First alarm at "+alarm:w==="mute"?"Silence is proved forever":"No alarm through tick 780",
    "The detector reports a rejected comparison. No general tag program has been connected to it.","Site 0");
  return done({title:"Clock comparison · free input",signal,alarm,listen:0,needle:null,trial,
    picks:[["loud","Late break"],["mute","Quiet forever"],["loud/X","Raise site 3"]],
    tests:["000000","111000","111001","001000"].map(x=>[x,x]),
    jumps:[[0,"Load"],[20,"Compare"],[25,"Beat"],[Math.min(last,644),"Last test"],[alarm??649,"Clock"]],
    rows:[["Sites 1, 3",contacts],["Five ticks later",beats]],
    footer:"At any tick, three low cells at −3, −2 and 0 are enough. The word you enter can be any eastern input."},alarm??649);
}

export function fieldPanel(s){
  const f=s.field;
  const select=pairs=>pairs.map(([w,title])=>`<button data-loop-input="${w}" data-loop-at="0" aria-pressed="${s.word===w}">${title}</button>`).join("");
  return `<div class="choice-chart loopback-chart cadence-chart">
    <div class="row spread"><h3>${f.title}</h3><span>${f.trial?"Diagnostic":"Ordinary orbit"}</span></div>
    <div class="row">${select(f.picks)}</div>
    <div class="row">${select(f.tests)}</div>
    <div class="reel-record">
      <div><h3>Last readings</h3><b data-field-time></b></div>
      ${f.rows.map(([label],i)=>`<div><span>${label}</span><b data-field-row="${i}"></b></div>`).join("")}
    </div>
    <div class="reel-record">
      <div><h3>Site ${f.listen}</h3><b data-field-trace></b></div>
      <div><span>${f.needle?"First "+f.needle:"Three lows"}</span><b data-field-alarm></b></div>
    </div>
    <div class="row">${buttons(f.jumps,"data-pass")}</div>
    <small>${f.footer}</small>
  </div>`;
}

export function displayField(panel,s,t){
  const f=s.field;
  const put=(k,v)=>panel.querySelector("[data-field-"+k+"]").textContent=v;
  put("time","Tick "+t);
  for(const e of panel.querySelectorAll("[data-field-row]")){
    const sample=f.rows[+e.dataset.fieldRow][1].findLast(([time])=>time<=t);
    e.textContent=sample?sample[1]:"Waiting";
  }
  put("trace",f.signal.slice(Math.max(0,t-12),t+1));
  put("alarm",f.alarm!=null&&t>=f.alarm?"Tick "+f.alarm:"Quiet");
}
