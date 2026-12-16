// Only the stand-alone diagnostic runs have an edit. The source queue
// cross-checks every live marked visit independently of the detector.
import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point} from "./program-trace.mjs";
import {check} from "./readback.mjs";
import {age,little,changes,lesson,taps,scan} from "./halt.mjs";
import {advance,undo} from "./halt-lab.mjs";
import {columns} from "./halt-lines.mjs";
import {invert,plate} from "./halt-register.mjs";

const wall=columns(13,0x13d6,0x1290,533),base=[...wall].reverse().join("");
const marks={
  eq:[47,58,46,41,[[299,154],[154,195],[312,180]]],
  ne:[25,32,61,19,[[115,91],[104,154],[115,91]]],
  gt:[55,61,151,15,[[234,193],[260,193],[206,208]]],
};
function panel(op,m,n){
  const [x,y,t,z]=marks[op],k=Math.min(m,n),anchor=533*k;
  const a=533*m+x,b=533*n+y;
  const data=[...base.repeat(Math.max(m,n)+1)];
  for(const j of [a,b])data[j-1]=1-data[j-1];
  return {seed:row(data.join(""),1,wall,base),a,b,anchor,probe:[t,anchor+z],k};
}

function start(sim,a,b){
  const same=b>a&&b-a<41;
  return point(sim,0,a,same?b-a+1:1,same?[0,b-a]:[0],"Start","Change exactly two sites",
    "The regular background changes at sites "+a+" and "+b+". Each position depends on just one count.",
    same?"Both sites":"First site");
}

export function compare(p){
  if(!/^(?:eq|ne|gt)\/(?:[0-9]|1[0-9]|20)\/(?:[0-9]|1[0-9]|20)$/i.test(p.word))
    throw Error("Use eq, ne or gt and two numbers from 0 to 20. Try eq/3/3.");
  const [op,u,v]=p.word.toLowerCase().split("/"),m=+u,n=+v;
  const {seed,a,b,k,anchor,probe}=panel(op,m,n);
  const sim=packedOrbit(seed,1677*k+360,-540,Math.max(a,b)+550,changes(p,probe));
  const first=scan(sim,0,"01"),answer={eq:m===n,ne:m!==n,gt:m>n}[op];
  const local=marks[op][4][1+Math.sign(m-n)][Number(!!p.flip)];
  check(sim.cell(...probe)===Number(!answer));
  check(first===(answer!==!!p.flip?local+1677*k:null));
  const symbol={eq:" = ",ne:" ≠ ",gt:" > "}[op];
  const events=[start(sim,a,b),point(sim,...probe,1,[0],"Test",m+symbol+n+" is "+answer,
    "Here zero means yes. The diagnostic reverses this computed bit after reading it. The starting sites stay the same.","Inverted result")];
  if(first===null){
    events.push(point(sim,local,anchor+1,11,taps(11),"Lock","The sender locks",
      "These eleven cells enter a set that absorbs every continuation. The detector will stay quiet forever.","Lock"));
  }else{
    check(sim.read(local,anchor+1,16)===little(0xadb,16));
    if(k)events.push(point(sim,local,anchor+1,16,taps(16),"Send","Launch the packet",
      "The starting station sends the same sixteen bits for every successful comparison.","Packet"));
    if(k>1){
      const i=Math.floor(k/2);
      check(sim.read(local+1677*i,anchor-533*i+1,16)===little(0xadb,16));
      events.push(point(sim,local+1677*i,anchor-533*i+1,16,taps(16),"Relay","Same packet farther west",
        "Each period of 533 sites takes 1,677 ticks to cross.","Packet"));
    }
  }
  events.push(point(sim,first??sim.end,0,2,[0,1],first?"Alarm":"Quiet",
    first?"First 01 at the origin":"No match at the origin",
    first?"Every earlier tick missed. The detector reads only these two fixed cells.":
      "This is the end of the displayed run. The local lock proves silence for all later ticks.","Sites 0–1"));
  return lesson(sim,p,events,probe,"Two positions on one repeating background",
    "Each defect can move independently. Try the same two counts with all three comparisons.",
    {first,local,answer,a,b});
}

// The two binary tag tables. Each token is a single high bit within zeros.
const token=(length,i)=>"0".repeat(i)+"1"+"0".repeat(length-1-i);
const C=token(12,0),G=token(24,1),U=token(18,2),D=token(18,3),P=token(36,4),Q=token(36,5);
const V=token(18,10),W=token(18,16),N=token(36,11),X=token(36,7);
export const grid={24:C,1:G,20:U,3:D,15:D,4:P+Q,5:Q+P,11:N,29:N,10:N,34:N,28:V,16:W};
function production(pace,i){
  if(pace)return grid[i]??"";
  const k=Math.floor(i/6);
  return [k===4?C:"",k===0?G:"",k%2?U:"",k%2?"":D,P+Q,Q+P][i%6];
}
export function fuel(h){
  let k=15;
  for(let i=0;i<h;i++)k+=36*(3**(h-i)+2*2**h+2**i);
  return k;
}
function offset(h){
  let k=1;
  for(let i=0;i<h;i++)k=Math.max(k+2**i+1,Math.floor(fuel(i+1)/129)+1);
  return k;
}
export function tape(h,m,n,pace,padded=true){
  const limit=2**h;
  const data=pace?
    N.repeat(limit-n)+V.repeat(n)+N.repeat(limit-m)+W.repeat(m):
    U.repeat(n)+D.repeat(m);
  const pad=pace&&padded?X.repeat(43*(offset(h)+m)-Math.floor(fuel(h)/36)):"";
  return C.repeat(3**h)+U.repeat(m)+D.repeat(n)+data+G.repeat(3**h)+P+pad;
}
function date(h,m,n){
  let j=15;
  for(let i=0;i<h;i++){
    j+=36*(3**(h-i)+m+n+2**i);
    [m,n]=[m>>1,(n+1-m%2)>>1];
  }
  return j;
}
export function splitHead(p){
  const pace=p.mode==="qpace";
  if(!/^[012]\/[0-4]\/[0-4]$/.test(p.word))
    throw Error("Use height / m / n. Try 1/0/1.");
  const [h,m,n]=p.word.split("/").map(Number);
  if(pace&&h!==1)throw Error("This preview uses height 1. Try 1/0/1 or 1/1/2.");
  if(m>=2**h||n>2**h)throw Error("At height "+h+", m must be below "+2**h+" and n at most "+2**h+".");
  const shift=offset(h),port=x=>(shift+x)*(pace?12:1);
  const {seed,a,b,probe,anchor}=panel("gt",port(n),port(m));
  const arrival=206+1677*port(m),edit=[arrival-1,2];
  const sim=packedOrbit(seed,arrival,-540,Math.max(a,b)+550,changes(p,edit));
  const first=scan(sim,0,"01"),k=pace?15+129*port(m):date(h,m,n);
  const clock=j=>pace||j<k?13*j+11:arrival;
  const events=[start(sim,a,b),point(sim,...probe,1,[0],"Test","The comparison is already decided",
    "A low bit launches a packet. A high bit locks the sender. The source trace below is computed separately.","Inverted result")];
  let q=tape(h,m,n,pace),visits=0;
  const initial=q.length;
  check(clock(k)===arrival&&sim.cell(...probe)===Number(m>=n));
  for(let j=0;j<=k;j++){
    const bit=q[0],phase=j%36;
    if(phase===15){
      visits++;
      const t=clock(j);
      check(sim.read(t-1,0,3)==="00"+bit);
      if(j<k){
        check(sim.read(t,0,2)==="00"&&bit==="0");
        if(j===15||j===k-36)events.push(point(sim,t-1,2,1,[0],"Miss","Command "+j+" reads zero",
          "The queue holds "+q.length+" bits. This head leaves sites 0 and 1 at 00 next tick. The detector keeps watching.","Head"));
      }else{
        events.push(point(sim,t-1,2,1,[0],"Head","Visit "+visits+" to phase 15",
          "Command "+j+" sees "+bit+" in a queue of "+q.length+" bits. "+
          (p.flip?"The diagnostic inverts the bit now.":"Change this bit to test its effect on the next tick."),"Head"));
        break;
      }
    }
    q=q.slice(1)+(bit==="1"?production(pace,phase):"");
  }
  const report=(q[0]==="1")!==!!p.flip;
  check(first===(report?arrival:null));
  if(m<n&&anchor>533){
    const i=Math.floor(port(m)/2),t=206+1677*i,site=anchor-533*i+1;
    if(!events.some(e=>e.tick===t))events.push(point(sim,t,site,16,taps(16),"Relay","Packet in flight",
      "This signal was sent before the source reached its decisive head. Its travel time sets the arrival.","Packet"));
  }
  events.push(point(sim,arrival,0,2,[0,1],first?"Alarm":"Quiet",first?"First 01":"No 01 at this visit",
    p.flip?"This separate experiment tests one tick. It has no guarantee about later behavior.":
    first?"This first report coincides with a marked one. All "+visits+" live phase-15 heads match the independent queue.":
    "The source continues growing forever. The sender lock excludes all future reports.","Sites 0–1"));
  return lesson(sim,p,events,edit,pace?"Each command takes thirteen ticks":"A variable wait before one command",
    pace?"Visit j uses ticks 13j + 10 and 13j + 11. Padding in the source tape sets the alignment.":
    "The comparison with the source uses a schedule. The physical detector has no schedule input.",
    {first,a,b,arrival,visits,initial,command:k,head:q[0]});
}

const patches={};
function preparation(child){
  const [t,k,tail]=child?[98,25,0x201]:[514,103,0x641];
  const lo=Array.from({length:41*k},(_,i)=>wall[(41*k-1-i+8*41)%533]).join("");
  return undo(lo+little(0xbce4fc8,30)+little(tail,1),t).slice(t);
}
export function direct(p){
  const child=p.mode==="qchild";
  if(!(child?/^(?:[0-9]|10)\/[01]$/:/^(?:[0-9]|10)\/1[01]$/).test(p.word))
    throw Error("Use 0 to 10 extra relays, then / and "+(child?"one bit.":"10 or 11."));
  const [n,w]=p.word.split("/"),b=Number(w.at(-1));
  const [t,k,offset,j,lock]=child?[98,25,5,23,3]:[514,103,0,88,29];
  const data=[...(patches[t]??=preparation(child))],pos=41*k+30-t+offset;
  if(!b)data[pos]=1-data[pos];
  const pin=41*(+n+k)+31,edit=[t,pin],end=t+55+129*(+n+k);
  const seed=row(data.join("").replace(/0+$/,""),41*n+1,wall);
  const sim=packedOrbit(seed,end,-540,pin+550,changes(p,edit));
  const first=scan(sim,0,"01");
  check(first===(b&&!p.flip?end:null)&&sim.cell(...edit)===Number(child||!!b));
  const events=[
    point(sim,0,pin-t+offset,1,[0],"Start","Tape "+w,
      child?"Only this cell changes with the input. Here the stored value is the complement of the input.":
      "The first command pops one and appends zero. The second input bit selects a single physical cell.","Input"),
    point(sim,...edit,1,[0],"Read",child?b?"The generated head":"A stray high bit":"Second command on "+w[1]+"0",
      (child?b?"The new one has reached the marked command.":"The tape has emptied. This bit is still high.":
        "The first append is complete. The head now contains "+b+".")+
      (p.flip?" The diagnostic changes just this site.":""),"Tap"),
  ];
  if(first){
    const tick=t+55,i=pin-31;
    check(sim.read(tick,i,17)==="0"+little(0xadb,16));
    events.push(point(sim,tick,i+1,16,taps(16),"Send","A detector packet leaves",
      "This packet travels 41 sites west every 129 ticks.","Packet"));
  }else{
    events.push(point(sim,b?t+44:t+lock,b?pin-30:41*(+n+j)+1,11,taps(11),"Lock","The line is blocked",
      b?"Lowering the real head prevents every future alarm.":"A different part of the initial context blocks a report for either value of the tap.","Lock"));
  }
  events.push(point(sim,end,0,2,[0,1],first?"Alarm":"Quiet",first?"First 01":"No report",
    first?"The packet arrives while the marked command is active.":"The earlier lock proves permanent silence.","Sites 0–1"));
  return lesson(sim,p,events,edit,"One physical tap needs the right context",
    "Change the input first. Then compare a diagnostic copy with the original run.",{first,pin});
}

let lower;
export function replaceHead(p){
  if(!/^[01-]$/.test(p.word))throw Error("Enter 1, 0 or − for empty.");
  const w=p.word==="-"?"":p.word,active=w==="1";
  const left=8-143*109,width=8-483-left;
  lower??=invert(plate(124-width,width-2)+"00",483)+plate(20-483,483);
  const payload=BigInt(advance(0x3b1,2*age(w)))<<63n|0x1c3f7353c1cdcca4n;
  const seed=row(lower+little(payload,73),left,[...plate(20-143,143)].reverse().join(""));
  const edit=active?[98,169]:undefined,sim=packedOrbit(seed,499,-540,760,changes(p,edit));
  const first=scan(sim,-2,"0011"),end=p.flip&&active?146:114;
  check(first===(active&&!p.flip?499:null));
  const events=[
    point(sim,0,76,1,[0],"Start",w?"Tape "+w:"Empty input",
      "The program appends a one on the first command if the head is high. The second command appends nothing.","Input"),
    point(sim,98,169,1,[0],"Read",active?"The whole generated tape is 1":"An inactive tap",
      active?"This bit distinguishes two complete queue records. "+(p.flip?"Invert it before the next step.":"Leave it high to execute the marked command."):
      "The queue has no generated letter. The physical site is high anyway.","Tap"),
  ];
  if(active)events.push(point(sim,end,57+end,24,[0,14,19],"Empty","The second command finishes",
    p.flip?"The valid zero record takes 24 strobes to empty.":"The one record takes eight strobes to empty.","Record taps"));
  const packet=parseInt([...sim.read(483,8,10)].reverse().join(""),2);
  check(packet===(first?49:429));
  events.push(point(sim,483,8,10,taps(10),"Packet","Register value "+packet,
    first?"49 leads to the report sixteen ticks later.":"429 keeps the alarm silent.","Low bit first"));
  events.push(point(sim,499,-2,4,taps(4),first?"Alarm":"Quiet",first?"First 0011":"No alarm",
    first?"This is the first match at the four fixed sites.":"The closed set of silent states excludes every later report.","Sites −2 to 1"));
  return lesson(sim,p,events,edit,"A one-cell change gives another valid record",
    "Two separate orbits start from the same seed. Only the diagnostic changes a generated tap.",
    {first,packet,empty:active?end:null});
}

export function syncHead(p){
  const end=6682;
  if(!/^[1-9][0-9]{0,3}\/[01]$/.test(p.word)||Number(p.word.split("/")[0])>=end)
    throw Error("Use tick 1 to 6681, then / and one bit. Try 5000/1.");
  const [t,b]=p.word.split("/").map(Number),edit=[t,t-end];
  const lo=28-41*(13*(Math.floor(end/533)+1)+5);
  const data=Array.from({length:28-lo},(_,i)=>wall[(27-lo-i+8*41)%533]);
  data[-end-lo]^=b;
  const seed=row(data.join("")+little(23992,15),lo,wall);
  const sim=packedOrbit(seed,end,-end-540,550,changes(p,edit));
  const first=scan(sim,0,"000111");
  check(first===((!!b!==!!p.flip)?end:null));
  const events=[
    point(sim,0,-end,1,[0],"Start","Tape 1"+b,
      "The first command appends zero. A copy of the second letter starts at site −6,682, encoded by a low cell for one.","Input"),
    point(sim,...edit,1,[0],"Ray","A moving input copy",
      "The effect moves one site right per tick. The signal at this point still controls the decision."+
      (p.flip?" This separate run inverts it now.":""),"Ray"),
    point(sim,end,0,6,taps(6),first?"Alarm":"Miss","Command one begins",
      first?"The first six-cell match arrives at the start of the test.":"100111 misses. No earlier tick matched either.","Sites 0–5"),
  ];
  return lesson(sim,p,events,edit,"Synchronize the test with a command",
    "The one-letter case runs here in full. The theorem permits any finite number of letters at larger spacings.",{first});
}
