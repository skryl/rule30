// Two stationary receivers. Clock alarms use physical columns only.
// Diagnostic flips are applied just after their displayed samples.
import {row} from "./engine.mjs";
import {scanSeed,scanOrigin} from "./scan.mjs";
import {columns} from "./halt-lines.mjs";
import {little} from "./halt.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {check} from "./readback.mjs";

const wall=columns(13,0x13d6,0x1290,533);
const rotate=v=>(v>>>12|v<<1)&8191;
const voteWall=columns(13,rotate(0x13d6),rotate(0x1290),533);
const sender=0x1f5cba9268729cn;
const pos=(n,i=0)=>Array.from({length:n},(_,k)=>i+k);
const found=(word,needle)=>{
  const k=word.indexOf(needle);
  return k<0?null:k+needle.length-1;
};

function setup({mode,word}){
  const fast=mode==="thirteen",period=fast?13:26,write=fast?7:19;
  const [bits,action=""]=word.split("/");
  const coded=!fast&&/^[01]{3}(?:\/[CN])?$/.test(word);
  if(!coded&&!/^[01](?:\/(?:[12]|C|[SP](?:0|[1-9]\d{0,2})))?$/.test(word))
    throw Error(fast?"Use 1, 0, 1/1 for a longer trip, or 0/S7 and 0/P7 for an edited lap.":
      "Use 1 or 0, three copies such as 101, 1/C to cancel, or 0/S7 and 0/P7 for a forced release.");
  const send=coded?bits.split("1").length>2:bits==="1";
  const cancel=action==="C",noise=action==="N",control=/^[SP]/.test(action);
  if(cancel&&(fast||!send))throw Error("Try 1/C or 101/C on the 26-tick clock to cancel a send.");
  if(control&&(send||+action.slice(1)>300))throw Error("Use 0/S0 through 0/S300, or P to change a pair.");
  const extra=/^[12]$/.test(action)?+action:0;
  const links=coded?0:(fast?11:25)+period*extra;
  const lap=coded?2:control?+action.slice(1):(fast?220:179)+129*extra;
  const trigger=period*lap,target=trigger+(fast?61:73),end=target+26;
  const pin=fast?1:5,pair=action.startsWith("P");
  const seed=coded?row(little(0x112015b3n|BigInt(parseInt([...bits].reverse().join(""),2))<<25n,63),1,voteWall)
    :row(little(send?sender:sender^(1n<<48n),53),41*links+1,wall);
  const edits=new Map();
  if(cancel||control)edits.set(trigger+(pair?write:0),pair?-2:pin);
  if(noise)for(let t=0;t<end;t++){
    const edge=t<=52?63-t:!send?11:t<=71?6:-2;
    if(send&&t>=target)break;
    edits.set(t,[edge+1,edge+2,edge+4]);
  }
  return {seed,links,fast,period,write,bits,coded,send,cancel,control,pair,noise,extra,
    trigger,target,end,pin,edits};
}

export function meterRun(p){
  const cfg=p.mode==="scanmeter"?scanSeed(p.word):setup(p);
  const {seed,links,fast,period,write,coded,scan,cancel,control,pair,noise,trigger,target,end,pin,edits}=cfg;
  const sim=packedOrbit(seed,end,-158,Math.max(160,41*links+160),edits,-26,true);
  const trace=sim.trace.join(""),remote=found(trace,"00");
  const local=fast?pos(end+1).map(t=>sim.cell(t,-11)).join(""):"";
  const alarm=fast?found(local,"00100"):remote,events=[],turns=[];
  const note=(...args)=>events.push(point(sim,...args));
  const bit=(t,x)=>((sim.traceWords[t]>>>(x+26))&1)^Number(edits.get(t)===x);
  const occupied=fast?-11:-13,select=fast?-7:-12,head=fast?-6:-7;
  let expected="1",empty=null;
  for(let t=0;t<=end;){
    const two=bit(t,select),present=bit(t,occupied);
    const tape=present?String(bit(t,head))+(two?bit(t,-2):""):"";
    const operand=bit(t,pin);
    const out=tape==="1"?"1"+(operand^Number(fast)):"";
    if(pair&&t===trigger+write){
      check(expected==="11");
      expected="10";
    }
    check(tape===expected);
    const next=t+(two?period-write:write);
    turns.push({t,tape,out,next,operand});
    if(!tape){empty=t;break;}
    expected=tape.slice(1)+out;
    t=next;
  }
  if(scan)Object.assign(cfg,scanOrigin(sim,cfg,note));
  const {send}=cfg,release=(send&&!cancel)||!!control;
  check(empty===(release?trigger+period+write:null));
  check(remote===(release?target:null)&&(!fast||alarm===empty));
  if(coded){
    note(0,26,3,pos(3),"Load","Three physical copies",
      "Change any of the three inputs here. Only the majority will influence the third append. No later input is needed.","Copies");
  }else if(!control&&!scan){
    const x=41*links+49;
    note(0,x,1,[0],"Load","One input at site "+x,
      "The two ordinary rows differ at this site alone. The source can activate the receiver on a scheduled lap.","Sender");
  }
  if(!coded&&!control&&!scan){
    const d=41*links;
    note(18,d+65,1,[0],"Read",send?"The source rereads its first write":"The source has no next command",
      send?"The source appends a one, then reads that new one on its marked command. The sender keeps growing. Its mark can empty the separate receiver.":"The receiver will keep cycling while the source stops.","Source bit");
    for(const i of [0,Math.floor(links/2),links-1]){
      const t=1441+129*i,x=d-41*i;
      const packet=sim.read(t,x+1,16)===little(0xadb,16);
      check(packet===send);
      note(t,x+1,16,pos(16),i?"Relay "+i:"Launch",packet?"Packet at site "+x:"No packet at site "+x,
        "The same 16 bits travel 41 sites west every 129 ticks. The stationary queue continues to work during the trip.","16 sites");
    }
  }
  if(control&&trigger>0)note(0,occupied,pin-occupied+1,[0,select-occupied,head-occupied],
    "Start","The receiver begins with one bit","This is a diagnostic copy of the quiet run. Only the selected command will be disturbed.","Queue");
  if(trigger>=period){
    const early=coded?0:trigger-period;
    if(early)note(early,pin,1,[0],"Wait","The last complete lap starts",
      "A singleton one becomes 11. The next command pops a one and returns to the same state.","Input");
    note(early+write,occupied,-1-occupied,[0,select-occupied,head-occupied,-2-occupied],"Pair",
      "Reread 11","The pair flag is high. Remove the first one. The second becomes the new head.","Queue fields");
    if(coded)note(26,5,1,[0],"Lap","The second lap also writes 11",
      "Any one bad copy still leaves both warm-up laps unchanged. Watch the next append at tick 52.","Operand");
  }
  const decision=turns.find(v=>v.t===trigger);
  note(trigger,pin,1,[0],"Write","Append "+decision.out,
    (cancel?"After this sample, restore the single input high. ":control&&!pair?"After this sample, flip this input. ":"")+
    (fast?"A high at site 1 writes 10. A low writes 11.":"Site 5 is the second bit of the new pair.")+
    (coded?" The three initial copies have already been combined by Rule 30.":""),"Operand");
  note(trigger+write,-2,1,[0],"Stored",pair?"Change the stored bit":release?"The zero is now stored":"A one is stored",
    pair?"Flip only site −2 after this sample to replace the second one with a zero.":"This is the literal second cell of the new pair. It will become the head.","Second bit");
  note(trigger+period,head,1,[0],"Head",release?"The stored zero becomes the head":"The one returns to the head",
    "A zero head leaves nothing behind. A one head can write another pair.","Head");
  note(trigger+period+write,occupied,1,[0],"Drain",release?"The receiver is empty":"The receiver is occupied",
    fast?"Watch the last five readings at site −11. The first 00100 ends precisely on the empty command.":"The occupancy bit is sampled on queue commands. The clock at −26 is checked every tick.","Occupied");
  note(target,-26,1,[0],"Clock",release?"The expected high is missing":"The high arrives on time",
    "The first two consecutive lows at site −26 are enough. The detector never reads the sender or calculates a lap number.","Remote clock");
  note(end,-26,1,[0],"End",release?"The alarm was recorded":"The queue keeps running",
    "The waiting queue holds at most two bits. Sending the same request from a general computation is an open problem.","Site −26");
  return finish(sim,{...p,flip:false},events,{span:78,siteAxis:true,canFlip:false,
    comparison:fast?trigger+20:target,meter:{...cfg,alarm,trace,local,remote,turns,empty}});
}
export function meterPanel(s){
  const {fast,coded,bits,noise,cancel,send,period,write,trigger,target,control,scan,invert}=s.meter;
  const select=(word,label,attr="")=>`<button data-loop-input="${word}" data-loop-at="0" aria-pressed="${s.word===word}" ${attr}>${label}</button>`;
  const trip=coded?bits:"111";
  const copies=[...trip].map((v,i)=>select(trip.slice(0,i)+(1-Number(v))+trip.slice(i+1)+(noise?"/N":""),
    `<small>Site ${26+i}</small><b>${v}</b>`,`data-pin="${i}" aria-label="Flip site ${26+i}, now ${v}"`)).join("");
  const jump=[[0,"Input"],[trigger,"Write"],[trigger+write,"Pair"],[trigger+period,"Head"],
    [trigger+period+write,"Empty?"],[target,"Clock"]];
  if(scan)jump.splice(1,0,[46,"FIFO"],[1310,"Read"],[14510,"Contact"]);
  else if(!coded&&!control)jump.splice(1,0,[1441,"Packet"]);
  const lap=fast?220:179;
  return `<div class="choice-chart loopback-chart repetition-chart meter-chart">
    <div class="row spread"><h3>${scan?"Scan and test":fast?"One-bit receiver":"Queue clock"} · ${period} ticks</h3><span>${control||cancel||noise||invert?"Diagnostic copy":"Ordinary orbit"}</span></div>
    ${scan?`<div class="row"><span>Tape</span>${["00","01","10","11"].map(w=>select(w,w)).join("")}</div>
    <div class="row"><span>Compare</span>${select(bits,"Ordinary")}${select(bits+"/X","Flip contact")}${bits[0]==="0"?select(bits+"/C","Veto"):""}</div>
    <div class="reel-record">
      <div><h3>Scan · (11, 00)</h3><b data-met-input>${bits}</b></div>
      <div><span>Pending</span><b data-met-pending></b></div>
      <div><span>Read back</span><b data-met-fifo></b></div>
      <div><span>Site 141153</span><b data-met-contact></b></div>
    </div>`:`<div class="row"><span>Sender</span>${select("1","Mark")}${select("0","Quiet")}${select("1/1","Farther")}</div>
    ${fast?"":`<div class="row"><span>Three copies</span>${select("111","Send")}${select("000","Wait")}</div>`}
    ${coded?`<div class="rep-copies">${copies}</div>
      <div class="row"><span>Disturb east</span>${select(bits,"Off")}${select(bits+"/N","Every tick")}</div>`:""}
    <div class="row"><span>Flip one cell</span>${coded?"":select("0/S"+lap,"Input")+select("0/P"+lap,"Stored bit")}${fast?"":select((coded&&send?bits:coded?"111":"1")+"/C","Veto")}</div>`}
    <div class="reel-record">
      <div><h3>Receiver queue</h3><b data-met-queue></b></div>
      <div><span>Command</span><b data-met-read></b></div>
      <div><span>Action</span><b data-met-action></b></div>
      <div><span>First empty</span><b data-met-empty></b></div>
    </div>
    <div class="reel-record">
      <div><h3>Site ${fast?"−11":"−26"} · live</h3><b data-met-bits></b></div>
      <svg data-rep-scope viewBox="0 0 306 66" role="img" aria-label="Live clock compared with its expected rhythm">
        <text x="0" y="16">Usual</text><text x="0" y="50">Now</text>
        <path class="rep-then"/><path class="rep-now"/><g></g>
      </svg>
      ${fast?'<div><span>−11 · 00100</span><b data-met-local></b></div>':""}
      <div><span>−26 · 00</span><b data-met-remote></b></div>
    </div>
    <div class="row">${jump.map(([t,l])=>`<button data-pass="${t}">${l}</button>`).join("")}</div>
    <small>${scan?"Watch site −26 for 00. This works for every input to this table. The bridge is used once.":noise?"Three cells just outside the protected region flip on every tick through the comparison.":coded?cancel?"Restoring site 5 cancels this send.":"One wrong copy is harmless. Flip a second one to reverse the decision.":control||cancel?"This comparison changes one cell just after its sample.":"Only the receiver can empty on a mark. The marked source keeps growing."}</small>
  </div>`;
}

export function displayMeter(panel,s,t){
  const {fast,trace,local,alarm,remote,turns,empty,period,scan,invert,read,pending,raw,value,coded,extra}=s.meter;
  const word=fast?local:trace,beat=fast?"1010010100111":"0111011010101";
  const put=(k,v)=>panel.querySelector("[data-met-"+k+"]").textContent=v;
  const show=(j,no="Quiet")=>j!==null&&j<=t?"Tick "+j:no;
  const r=turns.findLast(v=>v.t<=t);
  if(scan){
    put("pending",t<46?"Waiting":pending||"ε");
    put("fifo",t<800?"Waiting":t<1310?(read[0]||"ε")+" …":read.join("")||"ε");
    put("contact",t<14510?"Waiting":invert?raw+" → "+value:raw);
  }
  put("queue",r.tape||"ε");
  put("read","Tick "+r.t+" · lap "+Math.floor(r.t/period));
  put("action",!r.tape?"Stop":r.out?"Write "+r.out:"Pop "+r.tape[0]);
  put("empty",show(empty,"Occupied"));
  put("bits",word.slice(Math.max(0,t-12),t+1).padStart(13,"·"));
  if(fast)put("local",show(alarm));
  put("remote",show(remote));
  const path=(which,y)=>{
    let d="";
    for(let i=Math.max(0,t-38);i<=t;i++){
      const k=y-16*Number(which?word[i]:beat[i%13]);
      d+=(d?"V"+k:"M"+(68+6*(i+38-t))+" "+k)+"h6";
    }
    return d;
  };
  const scope=panel.querySelector("[data-rep-scope]");
  scope.querySelector(".rep-then").setAttribute("d",path(false,24));
  scope.querySelector(".rep-now").setAttribute("d",path(true,58));
  const marks=[];
  for(let i=Math.max(0,t-38);i<=t;i++)if(word[i]!==beat[i%13])
    marks.push(`<rect x="${68+6*(i+38-t)}" y="3" width="6" height="60"/>`);
  scope.querySelector("g").innerHTML=marks.join("");
  for(const b of panel.querySelectorAll("[data-loop-input]")){
    const w=b.dataset.loopInput,other=w.split("/")[0].length===3;
    const same=scan||(coded===other&&Number(w.endsWith("/1"))===extra);
    b.dataset.loopAt=same?t:other?52:0;
  }
  for(const b of panel.querySelectorAll("[data-pass]"))b.setAttribute("aria-pressed",String(+b.dataset.pass===t));
}
