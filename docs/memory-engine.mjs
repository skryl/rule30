// These experiments read the actual cells of a Rule 30 orbit. Timetables
// and layout constants are shared by all assignments to the input sites.
import {growth,diagnostics,builders} from "./growth-engine.mjs";
import {row} from "./engine.mjs";
import {A,B} from "./packet-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {rayOrbit} from "./ray.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {addressCodes,arithmeticCodes,transferPrefix,twoBanks,groundTape,encodedPairs,
  trit,transfer,tapCodes,dotPackets} from "./memory-data.mjs";

export const memory={
  ...growth,
  banks:["Two banks","50","Width",64,0],
  address:["Computed address","8","Hex gate",64,48],
  tape:["Routed pairs","01/11/00/10/11","Pairs",4,3],
  flow:["Delayed XOR","10","G and H",0],
  dot:["Count to address","0010/101/111","Data / A / B",0],
  match:["First match","1010/1011/0111","Data / A / B",0],
  alarm:["Three-state alarm","A","Program",3,0],
  collision:["Shared bit","101011/010111","A / B",0],
  coupled:["Two registers","415","Hex code",16,0],
  sequence:["Eight cells","1","Control K",16,0],
  scale:["Counter taps","0","First tap",0],
  nor:["NOR readback","2","Compare read",0],
  choice:["NOR selection","1","Edit visit",0],
  relay:["NOR handoff","1","Edit point",0],
  send:["Register handoff","01","U and X",0],
  archive:["Three copies","1","Bit",0],
};
export const editable=new Set([...diagnostics,"banks","address","tape","flow","coupled","sequence","nor","choice","relay","send"]);
const reverse=s=>[...s].reverse().join("");
const binary=(v,n)=>v.toString(2).padStart(n,"0");
const little=(v,n)=>reverse(binary(v,n));
const flips=(p,edit)=>p.flip?new Map([edit]):undefined;
const pair=p=>{
  if(!/^[01]{2}$/.test(p.word))throw Error("Enter two binary digits.");
  return [...p.word].map(Number);
};
function check(ok){
  if(!ok)throw Error("The physical orbit did not match the register layout.");
}
function banks(p){
  if(!["38","50"].includes(p.word))throw Error("Choose 38 or 50 cells.");
  const compact=p.word==="38";
  const [bits,delay,mask]=twoBanks[compact?0:1];
  const [clock,x0,x1,y0,y1,r]=[...binary(p.state,6)].map(Number);
  const header=bits.toString(2).split("").reverse().join("");
  const seed=row(`${r}${y0}${y1}${x0}${x1}${clock}${header}`);
  const P=4096,edit=[P,P+3+clock];
  const sim=rayOrbit(seed,4*P+delay,flips(p,edit));
  const events=[],writes=[];
  let target=clock, selected=clock?x0:x1;
  events.push(point(sim,0,0,6,[3,4,1,2],"Start","Initial banks",
    `X starts at ${x0}${x1} and Y at ${y0}${y1}. The clock will change X${clock}. The old value of X${1-clock} selects Y${selected}.`,"X0 X1 · Y0 Y1"));
  for(let i=1;i<=4;i++){
    const t=i*P,w=point(sim,t,t,6,[3,4,1,2],"W"+i,`X${target} and Y${selected}`,"","X0 X1 · Y0 Y1");
    const [old,a,b,c,d,s]=[...w.raw].map(Number);
    check(sim.read(t,t+6,header.length)===header);
    const changed=i===1&&p.flip;
    const next=(target?d:c)^Number(changed);
    w.info=`X${target} now holds ${target?d:c}. ${changed?"After this sample the diagnostic flips it. ":""}The next write goes to Y${next}. Y${selected} just changed to ${selected?b:a}.`;
    const e=point(sim,t+delay,t+delay,6,[0],"R"+i,`Read Y${selected}`,"","Output R");
    const bit=selected?b:a,pol=(mask>>(s+2*d+4*c))&1;
    if(!changed)check(+e.value===(old^bit^pol));
    e.info=changed?"This is the first read after the diagnostic flip. The next write will use the changed X bit.":
      `At the write, R was ${old}. XOR with Y${selected} = ${bit}${compact?" and polarity "+pol:""} gives ${e.value}. The other Y cell cannot change this read.`;
    events.push(w,e);
    writes.push({t,x:target,y:selected,bit,next,raw:w.value});
    target=s;
    selected=next;
  }
  return finish(sim,p,events,{span:76,center:t=>t+12,writes,edit,comparison:2*P,delay,compact});
}

function address(p){
  if(!/^[0-9A-F]$/.test(p.word))throw Error("Use a single hex digit from 0 to F.");
  const op=parseInt(p.word,16),[bits,P,delay,mask]=addressCodes[op];
  const [a,b,s,m0,m1,r]=[...binary(p.state,6)].map(Number);
  const header=little(bits,38),seed=row(`${r}${m0}${m1}${s}1${b}${a}${header}`);
  const edit=[P,P+3],sim=rayOrbit(seed,4*P+delay,flips(p,edit));
  const toggle=(op>>(a+2*b))&1;
  let selected=s;
  const events=[point(sim,0,0,7,[1,2,3],"Start","Initial memory",
    `The gate on A = ${a} and B = ${b} gives ${toggle}. S starts at ${s}, so M${s} will be the first target.`,"M0 M1 · S")];
  const writes=[];
  for(let i=1;i<=4;i++){
    const t=P*i;
    const w=point(sim,t,t,7,[1,2,3],"W"+i,`Write M${selected}`,"","M0 M1 · S");
    const [old,u,v,ptr]=[...w.raw].map(Number),changed=i===1&&p.flip;
    check(sim.read(t,t+7,38)===header&&ptr===(selected^toggle));
    const next=ptr^Number(changed),bit=selected?v:u;
    w.info=`M${selected} changed to ${bit}. M${1-selected} stayed at ${selected?u:v}. The gate sets S to ${ptr}. ${changed?"The diagnostic flips S before the next tick. ":""}Next target is M${next}.`;
    const e=point(sim,t+delay,t+delay,7,[0],"R"+i,`Read M${changed?1-selected:selected}`,"","Output R");
    const read=selected^Number(changed),data=read?v:u,pol=(mask>>(a+2*b+4*next))&1;
    check(+e.value===(old^data^pol));
    e.info=`R held ${old}. XOR with the polarity bit ${pol} and M${read} = ${data} gives ${e.value}. ${changed?"The diagnostic also redirected this read.":"Only the selected memory bit affects this read."}`;
    events.push(w,e);
    writes.push({t,selected,next,bit,raw:w.value.slice(0,2)});
    selected=next;
  }
  return finish(sim,p,events,{span:76,center:t=>t+12,edit,comparison:2*P,writes,delay,toggle,P});
}

function coupled(p){
  if(!/^[0-9A-F]{1,3}$/.test(p.word))throw Error("Use a hex instruction from 000 to FFF.");
  const op=parseInt(p.word,16),[b,a,z,d]=binary(p.state,4);
  const [c,e,...code]=little(arithmeticCodes[op],38);
  const seed=row([z,e,d,c,b,a,...code].join("")),P=1024,edit=[P,P+2];
  const sim=rayOrbit(seed,8*P,flips(p,edit)),events=[];
  for(let i=0;i<=8;i++){
    const t=i*P;
    const w=point(sim,t,t,6,[4,5,0,2],i?"W"+i:"Start",i?"Round "+i:"Initial registers","","X · Y in binary");
    const x=parseInt(w.value.slice(0,2),2),y=parseInt(w.value.slice(2),2);
    check(sim.read(t,t+6,36)===code.join("")&&w.raw[1]===e&&w.raw[3]===c);
    const change=i===1&&p.flip,pre=y^Number(change);
    const next=pre^((op>>x)&1)^(((op>>(4+x+4*(pre&1)))&1)<<1);
    w.info=`X = ${x} and Y = ${y}. ${change?"Flip the low bit of Y to give "+pre+". ":""}With X at ${x}, the next round ${next===pre?"holds Y at ":"changes Y to "}${next} and moves X to ${(x+3)%4}.`;
    w.x=x;w.y=y;
    events.push(w);
  }
  return finish(sim,p,events,{span:74,center:t=>t+12,comparison:3072,edit});
}
function sequence(p){
  if(!/^[01]$/.test(p.word))throw Error("The control bit is 0 or 1.");
  const [a,b,c,d]=binary(p.state,4),seed=row(`${d}${c}1${b}${a}00${p.word}`);
  const edit=[4,5],sim=rayOrbit(seed,32,flips(p,edit)),events=[];
  for(let i=0;i<=16;i++){
    const t=2*i,e=point(sim,t,t-1,9,[5,4,2,1],String(i),"Step "+i,"","A B C D");
    const [a,b,c,d]=[...e.value].map(Number);
    e.info=`AB = ${a}${b}. ${a&b?"Invert C. ":"Keep C. "}${a|b?"XOR the old C into D.":"Keep D."} The extra site E reads ${e.raw[0]}.${p.flip&&t===4?" Flip C after this sample.":""}`;
    check(e.raw[3]==="1"&&e.raw.slice(6)==="00"+p.word);
    events.push(e);
  }
  return finish(sim,p,events,{span:52,center:t=>t+2,comparison:6,edit});
}
function scale(p){
  if(!/^[012]$/.test(p.word))throw Error("Pick a starting tap from 0 to 2.");
  const i=+p.word,lap=384*(1<<i),[loc,[ax,by,dx,shear]]=tapCodes[i];
  const seed=row(B.slice(0,14)+"0"+B.slice(15),0,reverse(B),B);
  const sim=packedOrbit(seed,lap*16,-512,lap*16+512),events=[];
  for(let k=0;k<=16;k++){
    const t=k*lap,n=loc[3]+1;
    const e=point(sim,t,t-n,n,loc.map(j=>n-j-1),String(k),"Round "+k,"","Registers X · Y");
    const [a,b,d,z]=[...e.value].map(Number);
    e.x=(a^ax)+2*(d^dx);
    e.y=(b^by^(shear&(a^ax)))+2*z;
    e.info=`The four physical taps read ${e.value}. Decoding gives X = ${e.x}, Y = ${e.y}. ${e.x===0?"The next operation decrements Y modulo four.":"The zero branch is inactive."}`;
    e.value=`${e.x} ${e.y}`;
    events.push(e);
  }
  check(new Set(events.slice(0,16).map(e=>e.value)).size===16);
  return finish(sim,p,events,{span:68,center:t=>t-6,lap,loc});
}
function send(p){
  const [u,x]=pair(p),data=[...transferPrefix];
  data[data.length-21]=u;data[data.length-13]=x;
  const seed=row(data.join(""),21-data.length),edit=[8,12];
  const sim=packedOrbit(seed,251,-650,540,flips(p,edit)),events=[];
  events.push(point(sim,0,0,13,[0,8],"Start","Two inputs","U starts at site 0. The sender starts eight cells to its right.","U · X"));
  for(const [t,j,id,label,info] of [
    [5,13,"TX","Sender","One gate computes NOT X."],
    [8,12,"RX","Receiver","The result crosses into the receiving register. The diagnostic changes this cell alone."],
    [11,11,"Mix","XOR","The receiving register combines U with the delivered bit."]])
    events.push(point(sim,t,j,1,[0],id,label,info));
  for(let i=0;i<=2;i++){
    const t=31+108*i,j=-1-48*i;
    events.push(point(sim,t,j,1,[0],"M"+i,"Marker "+i,
      "The marker carries U OR X. Flipping the receiver replaces X by its complement in this expression."));
    events.push(point(sim,t+4,j-2,1,[0],"G"+i,"Next gate",
      "This gate inverts the marker. Both samples return 48 sites farther left after 108 ticks."));
  }
  return finish(sim,p,events,{span:72,edit,comparison:31});
}
function flow(p){
  const [g,h]=pair(p),bits=[...transfer.fixed];
  bits[272+21]=g;bits[272+24]=h;
  const seed=row(bits.join(""),-272,transfer.left),edit=[3176,-1392];
  const sim=packedOrbit(seed,4586,-2200,550,flips(p,edit));
  const events=[
    point(sim,0,21,4,[0,3],"Start","Two raw inputs","Two independently set bits enter a recurring three-cell gate and a second register.","G · H"),
    point(sim,3175,-1393,3,[0,1,2],"Gate","Sender inputs","These three neighbors determine the cell directly below the middle one.","Gate inputs"),
    point(sim,3176,-1392,1,[0],"G","Sender output","G is issued. Other signals can start while this one is still travelling."),
    point(sim,3178,-1041,1,[0],"H","Stored bit","This bit starts 350 sites away from the local copy of G.")
  ];
  for(let i=0;i<3;i++){
    const t=4469+52*i,j=-1475-24*i;
    const r=point(sim,t,j,9,[0,8],"In"+i,"Signal arrives","G and H now occupy two sites eight cells apart.","G · H");
    const e=point(sim,t+13,j+2,1,[0],"Out"+i,"Update H",`${r.value[1]} XOR ${r.value[0]} reaches the output site. The next receiver carries this value on the ordinary orbit.`);
    if(p.flip&&i){
      r.label="Later sample";
      r.info="These are the next two receiver sites. The edit may also change the circuit around them.";
      e.label="After the edit";
      e.info="The ordinary XOR circuit requires an intact control pattern. After the first edited transfer these samples may no longer follow that rule.";
    }else{
      check(+e.value===(r.value[0]^r.value[1]));
    }
    events.push(r,e);
  }
  return finish(sim,p,events,{span:108,edit,comparison:4482});
}
function archive(p){
  if(!/^[01]$/.test(p.word))throw Error("Use one data bit.");
  const seed=row("110"+p.word),sim=packedOrbit(seed,70,-580,580);
  const events=[
    point(sim,0,0,4,[3],"1","Original","The last cell of this four-site word carries the input."),
    point(sim,4,-4,12,[3,11],"2","Two copies","One copy starts at site −4 and the other at site 4.","Stored bits"),
    point(sim,68,-68,140,[3,131,139],"3","Three copies","All three copies exist together. Compare the four-cell words starting at −68, 60 and 68.","Stored bits"),
    point(sim,69,-69,132,[3,131],"Inc","Two counts","Two copies simultaneously advance one counter step.","New bits"),
    point(sim,70,-70,132,[3,131],"Back","Return","Both one-bit counters return to the original value.","New bits")
  ];
  return finish(sim,p,events,{span:162,center:()=>0});
}

// Invert a 28-tick pass over a requested left prefix. Only the next
// 56 rays can affect the low site. Inputs U and V are separate cells.
function tape(p){
  const pairs=p.word.split("/");
  if(pairs.length<2||pairs.length>8||pairs.some(s=>!/^[01]{2}$/.test(s)))throw Error("Enter two to eight bit pairs separated by /.");
  const [u,v]=binary(p.state,2);
  let left=groundTape;
  const keep=(1n<<56n)-1n;
  for(const [a,b] of [...pairs].reverse()){
    const cmd=BigInt(encodedPairs[+b])^BigInt(1-a);
    let window=cmd,prefix="";
    for(let j=left.length-1;j>=0;j--){
      let y=window<<1n;
      for(let i=0;i<28;i++)y^=(y>>1n)|(y>>2n);
      const bit=Number(y&1n)^left[j];
      prefix=bit+prefix;
      window=((window<<1n)|BigInt(bit))&keep;
    }
    left=prefix+little(Number(cmd),42);
  }
  const seed=row(left+u+"111"+v+"1",-left.length),edit=[28,-14];
  const sim=packedOrbit(seed,28*pairs.length,-720,550,flips(p,edit)),events=[];
  events.push(point(sim,0,0,6,[0,4],"UV","Input pair","Two input sites drive the first write. The pairs on the left are independent.","U · V"));
  const writes=[];
  pairs.forEach((pair,i)=>{
    const t=i*28,j=-14*i;
    const [u,v]=[...events.at(-1).value].map(Number);
    const used=u^Number(i===1&&p.flip);
    const [a,b]=[...pair].map(Number),c=a^(used&v&b),d=b^((1-used)&v);
    const pre=point(sim,t+5,j-37,6,[0,4],"P"+i,`Load pair ${i}`,
      `These cells hold A = ${a} and B = ${b} before the write. The incoming control pair is ${used}${v}.`,"A · B");
    const post=point(sim,t+28,j-14,6,[0,4],"W"+i,`Write pair ${i}`,
      (a!==c?"A flips. B stays unchanged.":b!==d?"B flips. A stays unchanged.":"Both values stay unchanged.")+
      (p.flip&&i===0?" The diagnostic flips the first output before the next tick.":" This result becomes the next control pair."),"New A · B");
    check(pre.value===pair&&post.value===`${c}${d}`);
    writes.push({pair,t:t+28,out:post.value,source:`${used}${v}`});
    if(i)events.push(point(sim,t+3,j+3,1,[0],"G"+i,"Read XOR",
      `The new gate reads ${used} XOR ${v}. The pair about to be written is still intact.`));
    events.push(pre,post);
  });
  return finish(sim,p,events,{span:82,edit,comparison:56,writes});
}
const marker=A+"01";
function tile(a,b){
  const base=B+A+B,first=A+B+B,second=B+B+A;
  return [...base].map((x,i)=>x^(a&(x^first[i]))^(b&(x^second[i]))).join("")+A.repeat(3)+B.repeat(3);
}
const blank=tile(0,0);
function markerTick(sim,site,limit,pattern=marker){
  for(let t=0;t<=limit;t++){
    let i=0;
    while(i<pattern.length&&sim.cell(t,site+i)===+pattern[i])i++;
    if(i===pattern.length)return t;
  }
  return null;
}
function queries(p){
  const dot=p.mode==="dot",simple=p.mode==="collision";
  const [data,a,b,...rest]=(simple?"0/":"").concat(p.word).split("/");
  const max=dot?3:6;
  if(rest.length||!b||!a||![a,b,data].every(z=>/^[01]+$/.test(z))||a.length!==b.length||a.length>max)
    throw Error(`Use two equal-length binary inputs of length 1–${max}, separated by /.`);
  const n=a.length;
  if(!simple&&data.length!==n+Number(dot))throw Error(`The first string must contain ${n+Number(dot)} memory bits.`);
  const pairs=[...a].map((bit,i)=>[+bit,+b[i]]);
  let seed,limit,base;
  if(dot){
    const time=3024*n,guards=Math.floor(time/20)+2;
    base=time+96*guards;
    limit=base+156*n;
    const memory=[...reverse(data)].map(d=>tile(0,d)).join("");
    const code=pairs.map(([x,y])=>{
      const command=x?"B":"A";
      return command+"B"+("B"+(y?"P":"B")).repeat(5)+"B"+command;
    }).join("");
    const packets=[...reverse(code)].map(c=>[...dotPackets[c]].map(t=>t==="A"?A:B).join("")).join("");
    seed=row(memory+blank.repeat(guards)+packets+marker,12-base-memory.length,reverse(B),B);
  }else if(simple){
    base=36;limit=36+240*(n-1);
    seed=row(pairs.map(([x,y])=>tile(x,y)).join(""),0,reverse(B),B);
  }else{
    base=12;limit=12+1248*(n-1);
    const memory=[...reverse(data)].map(d=>blank.repeat(7)+tile(0,d)).join("");
    const code=pairs.map(([x,y])=>tile(x,y)+blank.repeat(4)).join("");
    seed=row(memory+code+blank,-memory.length,reverse(B),B);
  }
  const site=simple?-4:12,sim=packedOrbit(seed,limit+(simple?0:83),-680,560);
  const first=markerTick(sim,site,limit);
  const answer=first===null?null:(first-base)/(dot?156:simple?240:1248);
  const events=[point(sim,0,site,16,[],"Start","Monitor armed",
    "Watch these same sixteen sites on every tick. The first complete marker reports a match.","Fixed detector")];
  const last=first??limit;
  if(dot)events.push(point(sim,base-1,site,16,[],"Wait","Before arrival",
    "The control packets are travelling. This is the last tick before the earliest possible report.","Fixed detector"));
  if(first===null){
    events.push(point(sim,last,site,16,[],"Off","Silent",
      "No pair has two ones. Lean proves the pattern can never reach this detector on this input.","Fixed detector"));
  }else{
    if(last>1&&events.at(-1).tick!==last-1)
      events.push(point(sim,last-1,site,16,[],"−1","One tick before","The window has not yet signalled.","Fixed detector"));
    const arrived=point(sim,last,site,16,[],"Hit",dot?`Count ${answer}`:`Index ${answer}`,
      (dot?`The arrival is ${last-base} ticks after the zero-count case. Every 156 ticks selects one more word.`:
        `The first pair of ones is at index ${answer}, counting from zero.`),"Fixed detector");
    arrived.value=String(answer);
    events.push(arrived);
    if(!simple){
      const q=point(sim,last+82,-21,3,[1],"Bit",`Data[${answer}]`,"The chosen bit has arrived at site −20. Its neighbors are 1 and 0.","Selected bit");
      const w=point(sim,last+83,-21,3,[1],"NOT","Inversion","The very next update reads the bit and writes its complement at the same physical site.","New bit");
      check(q.value===data[answer]&&+w.value===1-q.value);
      events.push(q,w);
    }
  }
  return finish(sim,p,events,{span:74,center:t=>simple?4:Math.max(-20,20-Math.max(0,t-last)/2),
    first,answer,data,base,a,b,site});
}
function alarm(p){
  if(!/^[ABM]{1,6}$/.test(p.word))throw Error("Use one to six instructions A, B or M.");
  const commands=[...p.word].map(x=>"ABM".indexOf(x)),ops=[...commands,...trit.tail];
  const m=ops.length,P=216*m,end=P+89;
  const data=trit.edge[m]+[...ops].reverse().map(i=>trit.packets[i]).join("")+trit.states[p.state];
  const seed=row(data,1-P-1024),sim=packedOrbit(seed,end,-696,110*m+550);
  const events=[],hits=[];
  for(let i=0;i<=commands.length;i++){
    const t=216*i,j=1+110*(m-i);
    const e=point(sim,t,j,16,[],i?"T"+i:"Start",i?"After "+p.word[i-1]:"Initial trit",
      "A swaps states 0 and 1. B swaps 1 and 2. M maps 0, 1, 2 to 1, 2, 1. The final test accepts state 1.","State");
    e.value=String(trit.states.indexOf(e.raw));
    check(e.value!=="-1");
    events.push(e);
  }
  const state=+events.at(-1).value;
  const pattern="00101011";
  for(let t=0;t<=end;t++)if(sim.read(t,-6,8)===pattern)hits.push(t);
  check((state===1&&hits.length===5&&hits.every((t,i)=>t===P+21+17*i))||(state!==1&&!hits.length));
  for(let i=0;i<5;i++){
    const t=P+21+17*i;
    const e=point(sim,t,-6,8,[],"D"+i,hits.length?"Alarm":"Silent",
      hits.length?"Sites −6 through 1 match 00101011. This signal repeats every 17 ticks forever.":
        "The detector did not match. On a rejected input it stays silent for all later ticks.","Detector");
    e.value=hits.length?"1":"0";
    events.push(e);
  }
  return finish(sim,p,events,{span:82,hits,P,final:state});
}

function single(p){
  const visits=p.mode==="choice",link=p.mode==="relay";
  if(!/^[12]$/.test(p.word))throw Error("Choose 1 or 2.");
  const j=-8008,alternate=p.word==="2";
  const edit=visits?(alternate?[2178,2178-3346]:[2144,2144-2690]):
    link?(alternate?[819,819-1033]:[803,803-1012]):[4005,j+4005];
  const end=visits?2186:link?838:4038;
  const sim=packedOrbit(row("1"),end,-4700,540,flips(p,edit)),events=[];
  function signal(t,ray,len,taps,id,label,text,role){
    const e=point(sim,t,t+ray,len,taps,id,label,text,role);
    events.push(e);
    return e;
  }
  signal(0,0,1,[0],"Start","One seed","One black cell between two blank backgrounds starts the entire computation.");
  if(visits){
    for(const [i,t,x] of [[0,2144,-2700],[1,2178,-3356]]){
      signal(t-1,x+10,3,[1,2],"G"+i,"NOR inputs","The gate has a high marker to the left of its two inputs.","Inputs");
      signal(t,x,11,[0,7,10],"S"+i,"Select one cell","Both command bits start high. A low selector targets the left command. A high selector targets the right.","Left · right · S");
      signal(t+5,x+6,3,[1],"B"+i,"Right command","The first receiver reads the right command.");
      signal(t+6,x+6,1,[0],"B′"+i,"Right answer","The receiver takes NOR with zero.");
      signal(t+7,x-1,3,[1],"A"+i,"Left command","The second receiver reads the left command.");
      signal(t+8,x-1,1,[0],"A′"+i,"Left answer","Exactly one receiver gets a zero command and returns a one.");
    }
  }else if(link){
    signal(803,-1012,1,[0],"G","First output","A NOR result supplies two different command sites.");
    signal(815,-1023,1,[0],"A","First copy","This command follows the original NOR result.");
    signal(818,-1032,1,[0],"B","Second copy","The next NOR uses this copy to produce the selector.");
    signal(819,-1046,14,[0,4,13],"S","New pair","The first two cells are the destination values. The last bit decides which one changes.","Left · right · S");
    signal(835,-1042,1,[0],"R","Right command","This command now feeds its own NOR.");
    signal(836,-1043,1,[0],"R′","Right answer","The other input is zero.");
    signal(837,-1046,1,[0],"L","Left command","The second command is read two ticks later.");
    signal(838,-1047,1,[0],"L′","Left answer","Exactly one command was changed. A fresh block repeats this operation every 80 ticks.");
  }else{
    signal(4004,j,3,[1,2],"G","NOR inputs","The three cells are a high marker, a command and an operand.","Inputs");
    signal(4005,j,1,[0],"W","Write zero","This output becomes a command for a different physical gate.");
    for(const [i,t] of [4009,4012,4037].entries()){
      signal(t,j-1,3,[1,2],"C"+i,"Command and input","Compare these two input cells with the next gate output.","Inputs");
      signal(t+1,j-1,1,[0],"Y"+i,"NOR result","The new bit is high only when both inputs are low.");
    }
  }
  return finish(sim,p,events,{span:86,lead:events[1].tick,edit,
    comparison:visits?edit[0]+8:link?838:alternate?4038:4010});
}
const makers={...builders,banks,address,coupled,sequence,scale,send,flow,archive,tape,dot:queries,match:queries,
  alarm,collision:queries,nor:single,choice:single,relay:single};
export const buildMemory=p=>makers[p.mode](p);
