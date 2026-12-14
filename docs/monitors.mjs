// Physical samples for the unbounded-memory and stop-test experiments.
// The optional comparison runs change a single cell after its sample.
import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish,invertCommands} from "./program-trace.mjs";
import {freshReplay} from "./fresh.mjs";
import {programs,adder} from "./controller-data.mjs";
import * as data from "./growth-data.mjs";
import {base,depth,root,branches} from "./watch-pace.mjs";

export const monitorModes={
  watch:["First match","71A09","Hex word",0],
  watchgate:["Gate to alarm","7","Hex gate",4,2],
  sensor:["Read and return","0100100000101010001","Input",2,1],
  fork:["Branch direction","1111","Four bits",0],
  fresh:["First write","3","Visits",0],
  couple:["New pairs","010/100/011","Old triples",4,1],
  echo:["Program the next pair","0011/0111/1011/1100","Tables",4,0],
  boundary:["Moving boundary","1","Commands",2,0],
};
export const canChange=["watch","fresh","couple","echo","boundary"];
const reverse=s=>[...s].reverse().join("");
const little=(v,n)=>reverse(v.toString(2).padStart(n,"0"));
const value=s=>parseInt(reverse(s),2);
const hex=(v,n=1)=>v.toString(16).padStart(n,"0").toUpperCase();
const flips=(p,edit)=>p.flip?new Map([edit]):undefined;
function check(ok){
  if(!ok)throw Error("The physical readout disagrees with the circuit.");
}
function groups(word,n,max) {
  const list=word.split("/");
  if(list.length>max||list.some(s=>s.length!==n||/[^01]/.test(s)))
    throw Error(`Enter 1 to ${max} groups of ${n} bits, separated by /.`);
  return list;
}

// An internal node stores its two child indices. Leaves are ranks 0..122.
// Read the physical bits at each pass boundary, low bit first. The score
// is the base-123 integer in Rule30/WatchDeadline.lean.
export function watchScore(bit){
  let score=0n,site=1;
  for(let i=0;i<depth;i++,site+=7){
    let k=site,node=root;
    while(node>=base)node=branches[2*(node-base)+bit(k++)];
    score=score*BigInt(base)+BigInt(node);
    for(let j=0;j<7;j++)if(bit(site+j)!==((50>>j)&1))
      return score*BigInt(base)**BigInt(depth-1-i);
  }
  return score;
}

// The detector watches the actual pair at every tick. The word-level
// comparison and the two permanent-silence certificates are independent.
function watch(p){
  const gate=p.mode==="watchgate",limit=gate?52:1024;
  if(!/^[0-9a-f]{1,64}$/i.test(p.word)||gate&&p.word.length!==1)
    throw Error(gate?"Choose one gate from 0 through F.":"Enter 1 to 64 hexadecimal digits.");
  const op=gate?parseInt(p.word,16):BigInt("0x"+p.word),a=p.state>>1,b=p.state&1;
  const input=gate?data.watchOpcodes[op]|(a<<14)|(b<<15):op;
  const seed=row("00"+little(input,gate?52:4*p.word.length),0,reverse(data.watchWall));
  const edit=[28,47],sim=packedOrbit(seed,limit,-540,660,flips(p,edit));
  const switchRun=!gate&&(input===0x882a2n||input===0x88aa2n);
  const passes=[],events=[],pauses=[];
  let first=null,locked=null,stalled=null,prev=null;
  for(let t=0;t<=limit;t++){
    const pair=sim.read(t,0,2);
    if(pair==="01"){
      check(!(t%4)&&passes.at(-1)?.marked&&locked===null&&stalled===null);
      first=t;
      pauses.push(t);
      events.push(point(sim,t,0,2,[0,1],"Hit","First match",
        `This is the first 01 at the two watched sites. The previous digit was ${hex(passes.at(-1).d)}. All ${t} earlier ticks were checked.`,"Detector"));
      break;
    }
    if(t%4)continue;
    check(pair==="00"&&!passes.at(-1)?.marked);
    const low=value(sim.read(t,2,12)),d=low&15,marked=[4,8,12].includes(d);
    // A diagnostic edit breaks the ordinary orbit. Begin the comparison
    // again on the edited row, immediately after the tick-28 sample.
    if(!p.flip||t>=edit[0]){
      const editing=p.flip&&t===edit[0];
      const score=watchScore(i=>sim.cell(t,i)^Number(editing&&i===edit[1]));
      if(prev!==null&&score>=prev)stalled??=t;
      prev=score;
      if(!editing&&data.silent.includes(low))locked??=t;
    }
    const last=t===limit||(t>=240&&(locked!==null||stalled!==null));
    passes.push({t,d,byte:hex(low&255,2),marked});
    if(marked||t===locked||t===stalled||last||[0,4,8,20,28,40,56,60,72,80,100,120,124,140,160,180,200,220].includes(t))pauses.push(t);
    const sample=(x,n,taps,label,info,role)=>events.push(point(sim,t,x,n,taps,t/4,label,info,role));
    if(gate&&!t){
      sample(16,2,[0,1],"Gate inputs",`Gate ${p.word} reads these two cells. The surrounding program determines which of the four input pairs will eventually report.`,"A · B");
    }else if(switchRun&&[0,20,56].includes(t)){
      const x=t===20?33:13;
      sample(x,1,[0],t===0?"Input bit":t===20?"New site":"Return",
        t===0?"The words 882A2 and 88AA2 differ only here. Both end at site 21.":
        t===20?"The two ordinary rows now differ only at site 33, twelve cells beyond the end of the original input.":
        "The complement of the original bit is back at site 13. Watch the first digit at tick 72.","Signal");
    }else if(!gate&&t===28){
      sample(47,2,[0],"Distant cell",
        p.flip?"Immediately after this reading only site 47 is inverted. Look for its effect back at the detector.":
        "With input 71A09 these are the two rightmost occupied cells. Try inverting site 47 and compare the low byte at tick 124.","Site 47");
    }else{
      const silent=locked!==null||stalled!==null;
      const label=marked?"Match pending":t===locked||t===stalled?"Silent forever":last?(silent?"Still silent":"View ends"):"Read digit "+hex(d);
      sample(2,8,[3,2,1,0],label,
        marked?`Digit ${hex(d)} passes the test. Four more physical ticks bring 01 to sites 0 and 1.`:
        t===locked?`The low 12 bits are ${hex(low,3)} in hex. The proof covers all future high bits. No later pass can report.`:
        t===stalled?`Between ticks ${t-4} and ${t} the score did not fall. Every pass leading to a first hit must lower the score. No future pass can report.`:
        last&&!silent?"There was no hit in the displayed interval. This view has not established permanent silence.":
        stalled!==null&&locked===null?"A previous pass failed the required score decrease. The word can keep growing, but the alarm stays silent.":
        `The low byte is ${hex(low&255,2)}. Digit ${hex(d)} misses the test. ${locked===null?"The whole word changes together and grows by one hex digit.":"The first digit now alternates between 2 and 5."}`,
        "Low digit");
    }
    if(last)break;
  }
  if(gate)check((op>>(a+2*b))&1?first===52:locked!==null&&locked<=20);
  const end=events.at(-1).tick;
  const trace=finish(sim,p,events,{span:86,edit,first,locked,stalled,passes,checkpoints:pauses,comparison:Math.min(140,end),center:()=>17});
  const highlight=trace.regions;
  trace.regions=t=>[[0,2,"pulse"],...highlight(t)];
  return trace;
}


// Sample every clock position, including all off-phase detector windows.
// The fixed 380-bit prefix is part of the detector, not the observed result.
function sensor(p){
  const addition=p.mode==="adder",schedule=p.mode==="schedule";
  const n=addition?72:schedule?8:20;
  const [left,watch]=data.sensor[p.state];
  let input=p.word,expected,operation;
  if(schedule){
    if(!/^[01]{8}$/.test(input))throw Error("Enter eight decision bits, earliest first.");
    expected=input;
    input=little(programs[value(input)],13);
  }else if(addition){
    if(!/^[01]{2}$/.test(input))throw Error("Enter the two operand bits A and B.");
    const [a,b]=[...input].map(Number);
    input=little(BigInt("0x"+adder)|(BigInt(a)<<5651n)|(BigInt(b)<<5691n),5692);
    expected="0".repeat(63)+[a^b,a&b,1-(a&b),1-a,1-(a|b),b,a,a,1-a].join("");
    operation=["XOR · sum","AND · carry","NAND","NOT A","NOR","Recover B","Recover A","Copy A","NOT A"];
  }else if(!/^[01]{1,40}$/.test(input))throw Error("Enter 1 to 40 input bits.");
  const seed=row(left+"1010"+input,1-left.length);
  const sim=packedOrbit(seed,373*n-8,-580,addition?5800:540);
  const events=[],visits=[],hits=[];
  for(let t=0;t<=sim.end;t++){
    let i=0;
    while(i<381&&sim.cell(t,i-379)===+watch[i])i++;
    if(i===381)hits.push(t);
  }
  for(let k=0;k<n;k++){
    const t=373*k,raw=sim.read(t,1,7),v=value(raw),q=sim.cell(t+6,1);
    const target=sim.cell(t+55,-31);
    check(q===+![19,37,51,69,83,101,115].includes(v)&&hits.includes(t+6)===!!q);
    check(sim.cell(t+22,-11)===1-q&&sim.cell(t+46,-24)===q&&sim.cell(t+46,-28)===p.state);
    for(let j=0;j<32;j++)check(sim.cell(t+55+10*j,j-31)===(q&p.state));
    const details=k===0||t+6===hits[0]||k===n-1;
    if(expected)check(q===+expected[k]);
    if(!k&&addition)events.push(point(sim,0,5656,41,[0,40],"In","Distant inputs",
      "Only these two cells vary between the four runs. The first 63 decisions will all be zero.","A · B"));
    else if(!k&&schedule)events.push(point(sim,0,5,13,[0,1,2],"In","Thirteen seed cells",
      "The seed records one choice of thirteen cells. The same controller decodes every requested sequence.","First three"));
    else if(details)events.push(point(sim,t,1,7,[0,1,2,3,4,5,6],k,"Read seven sites",
      `These are the current sites 1 to 7. Read low bit first they give ${v}. The controller will produce ${q} in six ticks.`,"Running input"));
    const report=point(sim,t+6,-3,5,[4],"Q"+k,q?"Alarm":"No alarm",
      `Round ${k}. The detector checks all 381 sites from −379 to 1. The last cell reads ${q}. ${q?"All 381 match.":"The last bit prevents a match."}`,"Site 1");
    if(addition&&k>=63){
      report.label=operation[k-63];
      report.info=`Round ${k} gives ${q} for ${report.label}. ${k<65?"The two successive decisions give a two-bit sum, low bit first.":"All samples still come from the same detector at site 1."}`;
    }
    events.push(report);
    visits.push({t,raw,q,target});
    if(!details)continue;
    events.push(point(sim,t+22,-11,1,[0],"R","Return bit","An incoming register holds the complement of the decision.","NOT Q"));
    const branch=point(sim,t+36,-18,12,[0],"B",q?"Left branch":"Right branch",
      "The twelve cells distinguish the two paths. Both lead back to the gate on the same schedule.","Path code");
    check(value(branch.raw)===(q?3671:3526));
    events.push(branch);
    events.push(point(sim,t+46,-28,5,[0,4],"G","AND inputs",
      p.state?"The first bit is 1. A hit can force the next decision high.":"The first bit is 0. Clear the register and let the next sample decide afresh.","Mode · Q"));
    events.push(point(sim,t+55,-31,1,[0],"A","Gate result","The physical AND output begins a journey of 31 sites to the right.","Return"));
    events.push(point(sim,t+365,0,1,[0],"B","Back at zero",
      k===n-1?`This replay ends after ${n} reads. The physical orbit keeps going.`:"The next current word is sampled in eight more ticks.","Return"));
  }
  check(visits.reduce((n,r)=>n+r.q,0)===hits.length);
  return finish(sim,p,events,{span:80,visits,hits,center:t=>addition&&t===0?5676:schedule&&t===0?10:-13,operation,input,lead:addition?23000:0});
}

function fork(p){
  if(!/^[01]{4}$/.test(p.word))throw Error("Enter four bits, such as 1111.");
  // The printed input is high bit first. Physical sites 15 to 18 are low bit first.
  const v=parseInt(p.word,2),seed=row(data.forkPrefix+little(5128+16*v,13),11-data.forkPrefix.length);
  const sim=packedOrbit(seed,30+333*4,-540,540);
  const events=[point(sim,0,15,4,[3,2,1,0],"In","Four inputs",
    "These four sites supply a NAND gate. Only 1111 gives zero. Change the last digit to flip site 15.","Inputs")];
  for(let k=0;k<4;k++){
    const t=30+333*k,b=sim.cell(t,1);
    check(b===(+(v!==15)^(k&1)));
    events.push(point(sim,t,1,1,[0],k,k?"Next selector":"NAND result",
      "Zero sends a register left. One sends a register right. Read the path fourteen ticks later.","Selector"));
    const branch=point(sim,t+14,-6,12,[0],"B",b?"Go right":"Go left",
      b?"The outgoing register moves from 1 to 2 in ten ticks.":"The incoming register moves from −7 to −13 in ten ticks.","Left flag");
    check(value(branch.raw)===(b?3526:3671));
    events.push(branch);
    const common=point(sim,t+24,-13,20,[1],"J","Shared return",
      "In either direction an incoming register at −13 now holds the complement. Both branches use the same next controller.","NOT selector");
    check(+common.value===1-b);
    events.push(common);
    events.push(point(sim,t+35,-19,1,[0],"A","Rightward leg",
      "The return circuit now carries the original selector one site right every ten ticks.","Carried bit"));
    events.push(point(sim,t+305,8,1,[0],"Z","Last hop",
      "The register has crossed 27 sites. Twenty-eight ticks later the opposite selector is ready.","Carried bit"));
    check(sim.cell(t+35,-19)===b&&sim.cell(t+305,8)===b);
  }
  events.push(point(sim,sim.end,1,1,[0],"↻","Ready again","The next four selections use the same timetable.","Selector"));
  return finish(sim,p,events,{span:86,center:()=>0});
}

function fresh(p){
  if(!/^[1-8]$/.test(p.word))throw Error("Use 1 to 8 visits.");
  const {sim,introduction,events:rounds}=freshReplay(+p.word,p.flip);
  const edit=[9,-8],events=[
    point(sim,0,-1,2,[0,1],"In","One digit","This pair is 10, giving digit 2. All other digits still agree with the reference.","Initial pair"),
    point(sim,8,-9,4,[0,1,2,3],"C","Incoming carry",
      "The first pair still agrees with the periodic background. Its right neighbor has already changed from 11 to 01.","Old · carry"),
    point(sim,9,-8,2,[0],"X","New storage",
      p.flip?"The comparison run now restores just this bit to its background value of 0.":"Site −8 first departs from the background here. This site becomes X, the next address bit.","Fresh X")
  ];
  check(introduction.word==="231333113"&&rounds.length===+p.word);
  const sample=(t,id,label,info)=>events.push(point(sim,t,t-19,4,[3,2,1,0],id,label,info,"A · X · Y · T"));
  for(const [k,r] of rounds.entries()){
    check(r.t===168+256*k&&r.address===(1^(k&1)^p.flip));
    sample(r.t,k,"Register arrives","The order is A, X, Y, T. The address A chooses which stored bit changes. Track the next value of X.");
    sample(r.t+104,"G","First operation","A has toggled. One of X and Y has toggled and its old value has been added to T by XOR.");
    sample(r.t+113,"X","Choose "+r.changed,`The updated X equals ${r.address}. Zero chooses Y and one chooses T. Compare the last two bits at the next checkpoint.`);
    sample(r.t+139,"W","Toggle "+r.changed,"The selected target changed. Restoring the single bit at tick 9 reverses this choice on every visit.");
    sample(r.t+244,"S","Hold AXY","These first three bits pass through the last twelve ticks of the round unchanged.");
  }
  sample(sim.end,"↻","Next visit","Compare the first three bits with the preceding read. The same physical register is ready again.");
  return finish(sim,p,events,{span:76,rounds,edit,comparison:281,center:t=>t-14});
}


function couple(p){
  const triples=groups(p.word,3,5),[base,left]=data.couple;
  const withPair=xy=>base.slice(0,581)+xy+base.slice(583);
  const patch=withPair(p.state.toString(2).padStart(2,"0"))+triples.map(s=>{
    const r=withPair(s.slice(0,2)).slice(512,640);
    return r.slice(0,16)+s[2]+r.slice(17);
  }).join("");
  const seed=row(patch,-512,left),edit=[21,59];
  const sim=packedOrbit(seed,468*4,-1440,1600,flips(p,edit));
  const events=[],oldTargets=[];
  for(let i=0;i<triples.length;i++){
    const j=512+128*i,bits=sim.read(0,j+69,2)+sim.cell(0,j+16);
    const out=sim.cell(37,j+53);
    check(bits===triples[i]&&out===(bits[2]^((1-bits[0])&bits[1])));
    oldTargets.push({j,bits,out});
  }
  let next=p.state.toString(2).padStart(2,"0");
  for(let k=0;k<=4;k++){
    const t=k*468,x=69-216*k;
    const read=point(sim,t,x,2,[0,1],"P"+k,k?"New pair":"Current pair",
      k?"The preceding gate supplied G and its complement. Now these two cells are the next operands.":"X and Y will each get a physical copy. Separate triples farther right are running at the same time.","X · Y");
    check(read.value===next);
    events.push(read);
    if(k===4)break;
    const arms=point(sim,t+3,x-3,4,[1,2,3],"N","Split the pair","A NOR gate and an inverted first operand supply the two gates one tick later.","NOR · ¬X · Y");
    const copy=point(sim,t+4,x-2,2,[0,1],"C","Read both copies","The two adjacent outputs equal X and Y. The next gate uses these cells directly.","U · V");
    const gate=point(sim,t+21,x-10,1,[0],"G","Choose the next pair",
      !k&&p.flip?"Flip the output after this sample. Both new cells now change.":"This bit is 1 only for U = 0 and V = 1. The next pair gets this bit followed by its complement.","G");
    check(arms.value===String(1-(+next[0]|+next[1]))+(1-next[0])+next[1]&&copy.value===next&&+gate.value===+(next==="01"));
    events.push(arms,copy,gate);
    const g=gate.value^(!k&&p.flip);
    next=String(g)+(1-g);
    if(!k)events.push(point(sim,37,565,1,[0],"Z","Old target",
      "The first preloaded triple has applied Z XOR ((NOT X) AND Y). The other preloaded triples finish on this same tick.","New Z"));
  }
  // The parallel old array is far outside the advancing pair's view.
  // Use a direct camera cut for its result rather than racing between them.
  return finish(sim,p,events,{span:108,oldTargets,edit,comparison:468,
    center:t=>t>=34&&t<55?565:Math.round(69-t*216/468)});
}

// Invert the five operations per instruction before tick zero. Restrict
// the row to the exact finite prefix needed for this list of operations.
function echo(p){
  const tables=groups(p.word,4,8);
  const tape=invertCommands("",tables.flatMap(w=>data.echoCommands[parseInt(w,2)]));
  const seed=row(tape+little(data.echoCodes[p.state],14),-tape.length);
  const gate=Math.min(1,tables.length-1),edit=[75*gate+5,5-45*gate];
  const sim=packedOrbit(seed,75*tables.length,-1100,540,flips(p,edit));
  const events=[],routes=[];
  let next=p.state;
  for(let k=0;k<=tables.length;k++){
    const t=k*75,x=-45*k;
    check(value(sim.read(t,x,14))===data.echoCodes[next]);
    const pair=next.toString(2).padStart(2,"0");
    const input=point(sim,t,x,14,[0,4],"I"+k,"Input "+pair,
      `The full 14-cell code gives ${pair}. The two highlighted cells show the complement of the first input and the input itself.${k===tables.length?" This is the last programmed pair.":""}`,"NOT C · C");
    events.push(input);
    if(k===tables.length)break;
    const table=tables[k];
    const late=point(sim,t+5,x+5,6,[0,4],"N","NAND selects",
      `The table gives ${table.slice(0,2)} for zero and ${table.slice(2)} for one. ${p.flip&&k===gate?"The comparison now inverts just the first cell.":"The second bit still holds the data input."}`,"NAND · B");
    check(late.value===String(+(next!==3))+pair[1]);
    const q=late.value[0]^(k===gate&&p.flip);
    const send=point(sim,t+17,x-9,6,[0,4],"S","Send selector","The second site carries the NAND result. The rest of the program remains in place.","One · Q");
    const load=point(sim,t+62,x-58,6,[0,4],"P","Before the write","The two receiving cells start high. Follow these same right-moving paths for another thirteen ticks.","Preload");
    check(send.value==="1"+q&&load.value==="11");
    next=parseInt(table.slice(2*q,2*q+2),2);
    routes.push({t,pair,table,q,next:table.slice(2*q,2*q+2)});
    events.push(late,send,load);
  }
  return finish(sim,p,events,{span:88,routes,edit,comparison:edit[0]+12});
}

function boundary(p){
  if(!/^[0-3]{1,8}$/.test(p.word))throw Error("Enter 1 to 8 command digits from 0 to 3.");
  const initial=data.boundary[p.state][p.word[0]]+little(9-p.state,4);
  const tail=[...p.word.slice(1)+p.word[0]].map(d=>reverse(data.boundary[0][d])).join("");
  const seed=row(initial,-460,tail),edit=[2,-2];
  const sim=packedOrbit(seed,2+312*6,-1600,540,flips(p,edit));
  const events=[point(sim,0,-4,4,[0],"In","Initial register",
    "The low site holds the complement of the starting bit. Two ticks prepare the first marker.","NOT X")],edges=[];
  let next=p.state;
  for(let k=0;k<=6;k++){
    const t=2+312*k,x=-2-144*k,n=2+228*k,d=+p.word[k%p.word.length];
    const reg=sim.cell(t,x),j=n-4*reg;
    check(reg===next&&sim.read(t,x+1,3)==="001");
    const marked=point(sim,t,x,4,[0],"X"+k,k?"Boundary "+j:"First marker",
      k?`The register is ${reg}. The last digit that differs from the periodic continuation has index ${j}. The cut is at ${n}.`:
      p.flip?"Invert only the marker after sampling. The command bits stay unchanged.":"This low bit selects the first command field to read. All later choices come from the orbit.","X");
    events.push(marked);
    edges.push({t,n,j:k?j:null,reg,d});
    if(k===6)break;
    const select=reg^(!k&&p.flip);
    const high=point(sim,t+70,x-72,2,[1],"H",select?"Use high bit":"Skip high bit",
      `Command ${d} presents its answer for X = 1, seventy digits after the cut.`,"If one");
    const low=point(sim,t+125,x-126,2,[1],"L",select?"Skip low bit":"Use low bit",
      `The answer for X = 0 sits 125 digits past the cut. The selected bit becomes the next marker.`,"If zero");
    check(+high.value===d>>1&&+low.value===(d&1));
    events.push(high,low);
    next=+(select?high:low).value;
  }
  return finish(sim,p,events,{span:88,edges,edit,comparison:314});
}

export const monitorBuilders={watch,watchgate:watch,sensor,schedule:sensor,adder:sensor,fork,fresh,couple,echo,boundary};
