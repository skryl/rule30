// Construct the two infinite backgrounds from the 46-tick temporal
// columns used by the tally tape. Low bits run from left to right.
import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {check} from "./readback.mjs";

const reverse=s=>[...s].reverse().join("");
const bits=(x,n)=>reverse(x.toString(2).padStart(n,"0")).slice(0,n);
function columns(x,n){
  const root=(1n<<23n)+1n,mask=(1n<<46n)-1n;
  let a=0x155555n*root,drive=0x1ffffdn*root;
  return [...x.toString(2).padStart(n,"0")].map(b=>{
    let next=drive<<1n;
    for(let k=1n;k<46n;k*=2n)next^=next<<k;
    next=(b==="1"?~next:next)&mask;
    drive=next|a;
    return a=next;
  }).reverse();
}
const pad=columns(0x18d5n,13),active=columns(0x193056a10c8fe0631aa33f79bafab26898373ef4076e00ee45a0e60b7e555n,242);
function route(labels,phase=3,half=null){
  return [...labels].map(c=>{
    const col=c==="D"?pad:active;
    const t=BigInt(half===null?(phase+23*(c==="B"))%46:phase%23+half);
    phase+=c==="D"?4:6;
    return col.map(a=>a>>t&1n).join("");
  }).reverse().join("");
}
const [low,high]=[0,23].map(i=>route("DDDADDDDDDD",19,i)).sort((a,b)=>a[328]-b[328]);
export {low,high};
const gain=route("ADBDBADAADDDADBDBA"),leader=gain+route("DDAAADBDBABDDADBDA");
const cards=[gain+route("DDAAADBBBBDADDDADA"),gain+route("DDAAAAADABDDDBDADA")];
const left=reverse(cards[0])+reverse(cards[1]);

function prepare(u,v,cmd){
  const stations=(u%2===0?cards[1]:"")+cards[cmd]+leader.repeat(u);
  const data=stations+bits(0x3636ca37c8n,38)+high+low.repeat(u+2)+high;
  const t=3818*u+46*v;
  const extended=row(data,-38-stations.length,left,low);
  // The observation frame advances one site per tick. Only the finite
  // patch needs to be calculated. Both phases at its exterior are fixed.
  const j=extended.start+t;
  const run=packedOrbit(extended,t,j,j+data.length-1);
  return row(run.read(t,j,data.length),j,left,low);
}

export function equity(p){
  const [u,v]=p.word.split("/").map(Number);
  if(!/^[0-6]\/[0-6]$/.test(p.word)||v>u)throw Error("Enter U/V with 0 ≤ V ≤ U ≤ 6. Try 1/0.");
  const seed=prepare(u,v,p.state),time=3818*u+46*v;
  const edge=(t,r)=>time+t-38-5048*r;
  const first=46*(u-v),editTick=first+(p.state?1955:1035);
  const edit=[editTick,edge(editTick,u)-(p.state?2581:1380)];
  const end=first+2*3910+2;
  const sim=packedOrbit(seed,end,edge(0,u)-8200,edge(0,u)+1200,p.flip?new Map([edit]):undefined);
  const events=[],stages=[],tests=[];
  const put=(...args)=>events.push(point(sim,...args));
  let a=u,b=v,r=u,t=0;
  put(0,edge(0,r)-17,9,[0,8],"In","Start with "+a+" and "+b,
    "Both scratch cells start clear. On each visit the comparison selects one of these cells. Follow the two amounts in the tiles.","Scratch");
  while(true){
    const j=edge(t,r),flag=sim.cell(t+2,j-1),pair=a+"/"+b;
    check(flag===Number(a===b));
    tests.push({t:t+2,pair,flag});
    const last=r===u+2&&flag;
    put(t+2,j-1,2,[0],"T"+tests.length,"Compare "+a+" and "+b,
      last?"The amounts agree again. The next command can start here.":
      flag?"They agree. The next gate sets how much U gains. V stays put.":
      "U is larger. The circuit increases V by one and tests the changed amounts 46 ticks later.","Equal");
    if(last)break;
    const x=sim.cell(t+20,j+3),y=sim.cell(t+20,j+11);
    check(x===flag&&y===1-flag);
    put(t+20,j+3,9,[0,8],"W"+tests.length,(flag?"Left":"Right")+" scratch cell selected",
      "The controller writes one at the selected site and clears it a tick later. The amounts are encoded by timing.","Write");
    const reads=[[t+2,pair+(flag?" · equal":" · U > V")]];
    let tag="V + 1";
    const start=t;
    if(!flag){t+=46;b++;}
    else{
      const cmd=r===u?p.state:r%2;
      const operand=sim.cell(t+1035,j-345),gate=sim.cell(t+1102,j-310);
      const change=p.flip&&r===u;
      check(operand===cmd&&gate===(cmd^Number(change&&!cmd)));
      put(t+1035,j-345,1,[0],"B","Read the written operand",
        change&&!cmd?"The diagnostic flips this cell after sampling. Compare the gate at the next checkpoint.":
        "The probe supplies a control bit for the gain card. The initial command at this station is 0"+(1-cmd)+".","Operand");
      put(t+1102,j-310,1,[0],"NOR","Gate result "+gate,
        "The result travels to a second card, where it determines the next delay.","NOR");
      const dt=1932+23*gate,control=sim.cell(t+dt,j+dt-2581);
      check(control===gate);
      const diff=1+(control^Number(change&&!!cmd));
      put(t+dt,j+dt-2581,1,[0],"Gain","A second card receives "+control,
        change&&cmd?"After sampling the diagnostic clears this bit. U gains only one.":
        "A zero adds one to U. A one adds two. The next test sees the changed difference.","Control");
      reads.push([t+dt,"Control "+control+(change&&cmd?" → 0":"")]);
      tag="U + "+diff;a+=diff;r++;t+=3818;
    }
    stages.push({t:start+2,after:t+2,tag,reads,result:a+"/"+b});
  }
  return finish(sim,p,events,{span:88,edit,comparison:first+3866,equity:{tests},
    schedule:["The next test reads the new pair",stages,
      "Each tile gives U/V at the following test. The cells supply the decision and gain. The numbers follow from the proved timing rule."]});
}
