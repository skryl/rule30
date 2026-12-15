// Return a physical packet west, one station every 129 ticks.
// All rows after initialization are consecutive ordinary Rule 30 rows.
import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point} from "./program-trace.mjs";
import {check} from "./readback.mjs";
import {lesson,little,taps} from "./halt.mjs";
import {portColumn,trials,west} from "./halt-port.mjs";

const packet=little(0xadbn,16);
function install(n,T,high){
  const data=little(0x1af8786329cn^(high?0n:1n<<32n),41);
  if(!T)return row(data,41*n+1,west);
  // For a prepared run solve the triangular inverse in the moving frame.
  // Only the finite input is installed. The forward player never resets it.
  const m=41*n-T;
  const medium=[...west.repeat(Math.ceil(m/533)).slice(0,m)].reverse().join("");
  const bits=Uint8Array.from(medium+data,Number);
  for(let u=0;u<T;u++){
    let c=0,r=0;
    for(let i=bits.length-1;i>=0;i--){
      const l=bits[i]^(c|r);
      bits[i]=l;r=c;c=l;
    }
  }
  return row(bits.join(""),1,west);
}

function extent(sim,t,limit){
  let i=0;
  while(i<limit&&sim.cell(t,i+1)===Number(west[((41*t-i-1)%533+533)%533]))i++;
  return i;
}

export function returnClock(p){
  const match=/^(BUILD|[1-9]|1[0-3])(\/0)?$/.exec(p.word);
  if(!match)throw Error("Choose 1 to 13 hops or BUILD. Add /0 for the quiet input.");
  const T=match[1]==="BUILD"?128:0,n=T?141:Number(match[1]),high=!match[2];
  const edge=41*n,launch=T+1168,target=launch+129*n+1,end=target+26;
  const sim=packedOrbit(install(n,T,high),end,-540,edge+1600);
  const firstTrial=17+(T?0:(13-n%13)%13);
  const reads=trials(sim,null,firstTrial),column=portColumn(sim),{first}=column;
  check(first===(high?target:null)&&first===(reads.at(-1).stay?null:reads.at(-1).t+8));
  const lengths=T?Array.from({length:T+1},(_,t)=>extent(sim,t,edge+41)):null;
  const events=[];
  const put=(t,x,w,id,label,note,role,indices=taps(w))=>
    events.push(point(sim,t,x,w,indices,id,label,note,role));
  if(T){
    check(lengths[T]>=edge&&sim.read(0,edge-81,82)==="0".repeat(82));
    put(0,edge-15,16,"Blank","The last two blocks start blank",
      "Sites 5700 through 5781 are all low. A finite patch to their left prepares the sender for tick 128.","Last 16 cells");
    put(64,edge-15,16,"Build","The matching strip is growing",
      "A longer prefix fits the same clock pattern. Many prepared cells can line up at once. A signal can travel at most one cell per tick.","Last 16 cells");
    put(T,edge-15,16,"Ready","Two new stations have formed",
      "The repeating medium now extends through site 5781. The sender has input "+Number(high)+". This preparation time was chosen in advance.","Last 16 cells");
  }else{
    put(0,edge+33,1,"Start","Input "+Number(high)+" at site "+(edge+33),
      "The receiver watches site 0 from the first tick. The sender starts "+edge+" sites to its right. Each station is 41 cells wide.","Input bit");
  }
  put(T+170,edge+195,7,"Write",high?"The queue writes 0110":"The original input is low",
    high?"Read four moving cells in tape order. The return signal will be made from this run without further edits.":
    "The same four positions belong to a different run. No signal will reach the clock.","Four taps",[6,5,3,0]);
  const stops=T?[0,1,2,70,n-1,n]:taps(n+1);
  if(high){
    // Verify every relay, including the ones skipped by the long guided tour.
    for(let j=0;j<=n;j++){
      const t=launch+129*j,b=edge-41*j;
      check(sim.read(t,b+1,16)===packet);
      if(j){
        check([30,6,7,8].map(x=>sim.cell(t-105,b+x)).join("")==="0110");
        check(sim.read(t-12,b+1,7)==="1100010");
      }
    }
    for(const j of stops){
      const t=launch+129*j,b=edge-41*j;
      if(j===1||j===n){
        put(t-105,b+6,25,j===n?"Local":"Copy","Station "+(n-j)+" recreates 0110",
          "Read offsets 30, 6, 7 and 8 relative to site "+b+". The packet has traveled for 24 ticks since the last station.","Local marker",[24,0,1,2]);
        put(t-12,b+1,7,j===n?"Drain":"Pop","A local queue reads its last one",
          "These seven cells encode a one-symbol queue. The next step leaves that local queue empty. This does not establish that the original program has halted.","Local tape");
      }
      put(t,b+1,16,j===0?"Launch":j===n?"Arrive":"Hop "+j,
        j===0?"The packet forms at site "+edge:j===n?"The packet reaches site 0":"Station "+(n-j)+" repeats the packet",
        j===n?"The first 01 at sites 0 and 1 is here. The missing high follows one tick later.":
        "Sites "+(b+1)+"–"+(b+16)+" carry the packet. Rule 30 reconstructs it 41 sites west in 129 ticks. The cells behind it keep changing.","16 packet bits");
    }
  }else{
    put(launch,edge+1,16,"Quiet","Compare the same launch site",
      "The low input has left this station quiet. There is no return flight to follow.","16 sites");
  }
  put(target,-3,4,high?"Loss":"Pass",high?"The clock misses a high":"The clock keeps its high",
    high?"Site 0 reads 000 for the first time. The same break appears across sites −3 to 0 as 0010.":
    "Sites −3 through 0 still read 0011. The quiet-input proof covers every later tick too.","Clock face");
  put(end,0,1,"Trace","Keep listening at site 0",
    high?"The observer needed only three successive lows. No packet address or travel time entered that test.":
    "The clock continues to repeat every thirteen ticks.","Receiver");
  const route={n,T,edge,launch,high,stops,lengths};
  const signal={column,first,receiver:{reads,target,firstTrial,route},compareAt:target};
  const view=lesson(sim,p,events,null,"Return a packet to site 0",
    "The guide visits selected relays. The receiver checks every tick, including those between visits.",signal);
  view.siteAxis=true;
  const regions=view.regions;
  view.regions=t=>[[0,1,"pulse"],...regions(t)];
  return view;
}

// Dots mark fixed stations. The moving pointer only interpolates between
// confirmed samples, independently of the live bits in the grid below.
export function returnChart(s){
  const {route:{n,T,edge,launch,high,stops},target}=s.signal.receiver;
  const base=T?"BUILD":String(n);
  const select=(b,on,label,at)=>`<button data-return-choice="${b+(on?"":"/0")}" data-return-at="${at}" aria-pressed="${base===b&&on===high}">${label}</button>`;
  const dots=Array.from({length:n+1},(_,i)=>`<circle cx="${8+284*i/n}" cy="16" r="${T ? 0.8 : 4}" />`).join("");
  return `<div class="choice-chart return-chart">
    <div class="row spread"><h3>Return to site 0</h3><button data-pass="${target}">Compare · ${target}</button></div>
    <div class="row">${["1","3","10","13"].map(b=>select(b,high,b+(b==="1"?" hop":" hops"),1168)).join("")}${select("BUILD",high,"141 · Build",0)}</div>
    <div class="return-rail">
      <div class="row spread"><span>Clock · 0</span><strong data-return-stage></strong><span>${edge} · Sender</span></div>
      <svg viewBox="0 0 300 32" role="img" aria-label="Return path from right to left">
        <path d="M8 16H292" stroke="currentColor" stroke-width="2" />
        <path data-return-length stroke="var(--aqua)" stroke-width="3" />
        <g fill="currentColor">${dots}</g>
        <g data-return-arrow fill="var(--accent)"><path d="M-8 16L4 8V24Z" /></g>
      </svg>
      <div class="row spread"><span data-return-window></span><b data-return-bits></b></div>
      <p data-return-note></p>
    </div>
    <div class="row"><span>Input</span>${select(base,true,"1 · Send",launch)}${select(base,false,"0 · Quiet",target)}
    ${T?'<button data-pass="128">Ready · 128</button>':""}</div>
    ${high?`<div class="row"><span>Visit site</span>${stops.map(j=>`<button data-pass="${launch+129*j}">${edge-41*j}</button>`).join("")}</div>`:""}
    <small>${T?"The tour skips intermediate stops. All 141 hops run in the simulator. ":""}The arrow estimates progress between stops. The 16 live bits come from the numbered sites.</small>
  </div>`;
}

export function displayReturn(panel,s,t){
  const {route:{n,T,edge,launch,high,lengths},target}=s.signal.receiver;
  const el=k=>panel.querySelector("[data-return-"+k+"]");
  const build=t<T,fly=high&&t>=launch&&t<target;
  const progress=Math.max(0,Math.min(n,(t-launch)/129));
  const j=high?Math.floor(progress):0,b=edge-41*j,x=build?edge-15:b+1;
  const word=s.read(t,x,16);
  el("stage").textContent=build?Math.floor(lengths[t]/41)+" / "+n+" ready":
    fly?j+" / "+n+" hops":t>=target?(high?"First loss · "+target:"In phase"):t<launch?"Waiting":"Quiet";
  el("arrow").setAttribute("display",fly?"inline":"none");
  el("arrow").setAttribute("transform","translate("+(292-284*progress/n)+" 0)");
  const r=build?8+284*lengths[t]/edge:292;
  el("length").setAttribute("d",build?"M8 16H"+r:high&&t>=launch?"M292 16H"+(292-284*j/n):"");
  el("window").textContent="Sites "+x+"–"+(x+15);
  el("bits").textContent=word;
  el("bits").classList.toggle("matched",fly&&word===packet);
  el("note").textContent=build?"The pattern matches through site "+lengths[t]+". At tick 128 two formerly blank blocks will be ready.":
    !high?"The low input keeps the receiver in phase. No packet travels west.":
    t<launch?"Watch the sender at site "+edge+". The four-bit write is at "+(T+170)+", the packet at "+launch+".":
    t>=target?"The clock at site 0 missed a high at tick "+target+". The clock face was 0010.":
    b===0?"The packet has arrived. One more tick will break the clock.":
    "Last stop at "+b+". Next stop at "+(b-41)+" in "+(launch+129*(j+1)-t)+" ticks.";
}
