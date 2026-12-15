// A period-13 receiver. No scan function needs a candidate break date.
import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point} from "./program-trace.mjs";
import {check} from "./readback.mjs";
import {changes,lesson,little,taps} from "./halt.mjs";

const slab=little(0xf3f95bdee68e07a4211d69845f39d2976760e72f789c989cf086f3f6f38ce50e090e6b9ec98fc9d4713f683f2b4de09620f4ba18f9b88bc5968746ec367964b51329cn,533);
export const west=[...slab].reverse().join("");
function pair(m,change){
  const xs=[...slab.repeat(m+1)+"001001"];
  if(change)xs[533*m+18]=String(1-xs[533*m+18]);
  return row(xs.join(""),1,west);
}

// Restart an earlier run in phase, retaining only the finite eastern
// segment in the causal cone of the desired first error.
function restart(k){
  const m=Math.floor((k+124)/129),age=13*(4+129*m-k),n=25+13*k;
  const sim=packedOrbit(pair(m,true),age,1,n);
  return row(sim.read(age,1,n),1,west);
}

function install(word){
  if(/^\d{1,4}$/.test(word)){
    const k=Number(word);
    if(k>2048)throw Error("The browser replay covers 0 to 2048 quiet trials.");
    return {seed:restart(k),k,request:true};
  }
  const group=/^(\d{1,2})\/([01])(?:\/(\d{1,4}))?$/.exec(word);
  if(!group)throw Error("Try 2/1, 2/0, or a number of quiet trials from 0 to 2048.");
  const m=+group[1],request=group[2]==="1",k=4+129*m;
  if(m>15)throw Error("Choose a block from 0 to 15 in the browser replay.");
  if(group[3]!==undefined&&+group[3]>k-Number(request))
    throw Error("Choose a quiet trial from 0 through "+(k-Number(request))+".");
  return {seed:pair(m,request),m,request,k,j:group[3]===undefined?undefined:+group[3],site:533*m+19};
}

// Read site zero, every tick. Check the first 000 against a two-tap
// listener, a period comparison, and the independent spatial detector.
export function portColumn(sim){
  const bits=new Uint8Array(sim.end+1);
  let first=null,pair=null,broken=null,across=null;
  for(let t=0;t<=sim.end;t++){
    const b=bits[t]=sim.cell(t,0);
    if(first===null&&t>=2&&!b&&!bits[t-1]&&!bits[t-2])first=t;
    if(pair===null&&t>=9&&!b&&!bits[t-9])pair=t;
    if(!broken&&t>=13&&b!==bits[t-13])broken={tick:t,old:bits[t-13],bit:b};
    if(across===null&&sim.read(t,-3,4)==="0010")across=t;
  }
  check(first===pair&&pair===across&&across===(broken?.tick??null));
  check(!broken||broken.old===1&&broken.bit===0);
  return {bits,first,broken,site:0,lag:13,pattern:"000",across,pair};
}

export function trials(sim,edit,start=17){
  const reads=[];
  for(let t=start;t<=sim.end;t+=13){
    check(sim.read(t,1,3)==="110");
    const raw=sim.read(t,4,5);
    const tap=edit&&t===edit[0]?edit[1]-4:-1;
    const word=tap>=0&&tap<5?raw.slice(0,tap)+(1-raw[tap])+raw.slice(tap+1):raw;
    const [a,b,c,d,e]=[...word].map(Number);
    const stay=!!(a&&(b||c||!(d||e)));
    reads.push({t,word,raw,stay});
    if(!stay)break;
  }
  return reads;
}

export function portClock(p){
  const {seed,k,m,request,site,j=Math.floor(k/2)}=install(p.word);
  const target=25+13*k,end=target+26;
  const edit=k?[17+13*j,4]:undefined;
  const changed=edit&&p.flip;
  const sim=packedOrbit(seed,end,-540,(site??0)+560,changes(p,edit));
  const column=portColumn(sim),{first}=column;
  const reads=trials(sim,changed&&edit),last=reads.at(-1);
  check(first===(last.stay?null:last.t+8));
  check(first===(changed?edit[0]+8:request?target:null));

  const events=new Map();
  function put(t,x,n,id,title,info,role){
    events.set(t,point(sim,t,x,n,taps(n),id,title,info,role));
  }
  const about=site?"The two starting rows differ only at site "+site+". This copy "+(request?"changes":"keeps")+" the reference bit.":
    "Only the first "+target+" cells east of site 0 come from a prepared snapshot. The rest of that side is blank.";
  put(0,site??0,1,"In",site?"Start "+site+" sites east":"Start with a finite input",
    about+" The listener always watches site 0, one cell per tick.",site?"Initial bit":"Site 0");
  put(13,0,1,"Sync","The first cycle repeats",
    "Site 0 just read 0110101111001. Look for three consecutive zeros in this column.","Site 0");
  function trial(i){
    const r=reads[i];
    if(!r)return;
    const note=r.raw!==r.word?"Flip site 4 after this reading. The input changes from "+r.raw+" to "+r.word+". ":
      edit&&i===j?"Flip site 4 on a diagnostic copy to force an earlier break. ":"";
    put(r.t,4,5,i===j&&edit?"Bit":r.stay?"Wait":"Send","Trial "+i+(r.stay?" · keep time":" · send the signal"),
      note+(r.stay?"These five cells restore the entrance thirteen ticks later.":"The clock will miss a high eight ticks later."),
      "Sites 4–8");
  }
  trial(0);
  if(edit){
    trial(j);
    if(!changed)put(edit[0]+8,-3,4,"Safe","Another ordinary high",
      "Site 0 repeats its value from thirteen ticks ago. On the diagnostic copy this is the first missed high.","Sites −3 to 0");
  }
  if(!changed)trial(k);
  if(first!==null){
    put(first-1,0,2,"Near","One more zero would break the clock",
      "Sites 0 and 1 have just reached 01. The last two samples of site 0 are zero. The usual next bit is one.","Sites 0–1");
    put(first,-3,4,"Low","A missing high at site 0",
      "Read 0010 across this row and 000 down the column. Site 0 also reads zero nine ticks back. All three tests first succeed now.","Sites −3 to 0");
  }else{
    put(target,-3,4,"High","The reference keeps time",
      "The changed initial row misses this high. The reference returns 0011 and will keep repeating the thirteen-tick rhythm forever.","Sites −3 to 0");
  }
  put(end,0,1,"End",first===null?"The clock repeats forever":"After the first break",
    first===null?"The simulation stops here. Lean proves the clock remains quiet on every later tick.":
    "The alarm remembers the first missing high. The result here only concerns the first break.","Site 0");
  const receiver={k,m,site,request,reads,target,j};
  const signal={column,first,receiver,compareAt:edit?edit[0]+8:target};
  const view=lesson(sim,p,[...events.values()],edit,"A clock with no deadline",
    "The five inputs explain the return. Only the live column is needed to detect the missing high.",signal);
  const regions=view.regions;
  view.center=t=>t===0&&site?site:2;
  view.siteAxis=true;
  view.regions=t=>[[0,1,"pulse"],...(t>=17&&t<=last.t&&(t-17)%13===0?[[4,5,"data"]]:[]),...regions(t)];
  return view;
}
