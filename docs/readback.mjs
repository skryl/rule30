// All program decisions are read from an ordinary Rule 30 run. The decoded
// register values below are assertions, never inputs to the evolution.
import {GATES} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {compile,cost,detector,program} from "./commands.mjs";
import * as data from "./controller-data.mjs";

export const check=ok=>{if(!ok)throw Error("The physical readback disagreed with the program.");};
export const gate=(g,a,b)=>g>>(a+2*b)&1;
export const hold=n=>Array(n).fill(3);
const prepare=(a,b)=>[...data.prelude,...program(`${a}${b}-`),...data.routes[6]];

export function runCommands(p,commands,x=0n,edit){
  const t=cost(commands),seed=compile(commands,x,t+600);
  const sim=packedOrbit(seed,t,-550,900,p.flip?new Map([edit]):undefined);
  const {first,locked}=detector(sim,t),events=[],end=first??locked;
  const put=(...args)=>{
    const e=point(sim,...args);
    check(e.tick<=end&&(!events.length||events.at(-1).tick<e.tick));
    events.push(e);
    return e.value;
  };
  const finishRun=(extra={})=>{
    if(first!==null)put(end,0,2,[0,1],"Hit","First report",
      `The detector reads 01 for the first time. Every earlier tick through ${end-1} was checked.`,"Detector");
    else put(end,1,13,[0],"Safe","Silent forever",
      "The 13 cells are now in a set that stays silent, regardless of the higher cells. This covers every future tick.","Site 1");
    return finish(sim,p,events,{span:92,first,locked,edit,comparison:end,...extra});
  };
  return {sim,first,put,finishRun};
}

function setup(put,a,b,c){
  put(0,0,3,[0,1],"Set","Prepare the pair",
    "The left half contains the program and both input pulses. The right side starts blank. Playback skips ahead to the end of the long setup.","Detector");
  check(put(5094,-5,8,[0,7],"A","The first NAND","The first pulse reaches a register holding 1. The answer will be NOT A.","A · register")===a+"1");
  check(put(5194,-5,8,[0,7],"B","The second NAND","The second pulse uses the result of the first NAND in the same register.","B · NOT A")===String(b)+(1-a));
  check(+put(5294,2,1,[0],"N","Before the clear","The second NAND has finished. The next command sets the register to zero.","NAND")===1-(b&(1-a)));
  check(put(5394,2,1,[0],"0","Register cleared","The pulses have gone. Other cells to the right still distinguish all four input pairs.","Register")==="0");
  const third=c!==undefined;
  const read=put(5600,third?-5:2,third?16:9,third?[7,15,0]:[0,8],"QR","Two computed bits",
    `Site 2 holds Q = A XOR B. Site 10 holds R = NOT A. ${third?"A third pulse supplies C for a new NAND.":"These two answers can take all four values."}`,
    third?"Q · R · C":"Q · R");
  check(read===String(a^b)+(1-a)+(third?c:""));
}

export function decoder(p){
  const drive=p.mode==="drive",third=p.mode==="third";
  if(drive?!/^[QR]$/.test(p.word):!/^[0-9A-F]$/i.test(p.word))
    throw Error(drive?"Choose Q or R as the cell to flip.":"Use one gate number, 0 through F.");
  const a=p.state>>(third?2:1),b=p.state>>Number(third)&1,c=third?p.state&1:undefined;
  const g=drive?2:parseInt(p.word,16),edit=drive?[5600,p.word==="Q"?2:10]:undefined;
  const ops=drive?data.drive:third?[...program(c+"-"),...data.freshReaders[g]]:[...program("-"),...data.readers[g]];
  const commands=prepare(a,b).concat(ops,data.final);
  const {sim,put,first,finishRun}=runCommands(p,commands,0n,edit);
  setup(put,a,b,c);
  const q=a^b^Number(p.flip&&p.word==="Q"),r=(1-a)^Number(p.flip&&p.word==="R");
  const t=cost(commands)-cost(data.final),v=gate(g,q,third?c:r);
  if(third){
    check(+put(5700,2,1,[0],"N","Use the third operand",
      "A real NAND of Q and C is in the register. Its value survives the next clear.","NAND(Q,C)")===1-(q&c));
    check(put(5800,203,40,[0,39],"QR","Read the saved pair",
      "After a second clear both values can be read at sites 203 and 242. Site 86 carries the most recent NAND.","Q · R")===String(q)+r);
    check(sim.cell(5800,86)===1-(q&c)&&sim.cell(5800,2)===0);
  }else if(!drive){
    check(put(5700,64,37,[0,36],"QR","Stored after a clear",
      "The register is zero. The two inputs of the next operation are present at sites 64 and 100.","Q · R")===String(q)+r);
    check(sim.cell(5700,2)===0);
  }else{
    put(5700,2,1,[0],"0","Clear before the test",
      "The decoder is fixed. Compare the final report after flipping only Q or only R just after tick 5,600.","Register");
  }
  const keep=!third&&!drive;
  const result=put(t,2,keep?9:1,keep?[0,8]:[0],"Out","An answer at site 2",
    `${GATES[g].name}(${q}, ${third?c:r}) = ${v}. ${keep?"R remains at site 10. ":""}A one at site 2 gives a report one tick later.`,keep?"Answer · R":"Answer");
  check(result===String(v)+(keep?r:"")&&first===(v?t+1:null));
  return finishRun({comparison:t,lead:5050});
}

export function bankRead(p){
  const poll=p.mode==="bankpoll",computed=p.mode==="bankroute",diagnostic=p.mode==="bankflip";
  if(poll?!/^[0-9A-F]$/i.test(p.word):!/^([1-9]|1[0-2])$/.test(p.word))
    throw Error(poll?"Choose the test with one gate number, 0 through F.":"Choose a delay of 1 through 12 pairs.");
  const a=p.state>>1,b=p.state&1,m=1-a,q=a^b^Number(p.flip);
  const pairs=poll?4:+p.word,g=poll?parseInt(p.word,16):null;
  const prefix=computed?prepare(a,b).concat(data.router):hold(10);
  const dispatch=poll?[...data.polls[g],95-cost(data.polls[g]),3]:data.returnBank;
  const ops=poll?"":diagnostic?"-":"1?";
  const commands=prefix.concat(hold(2*pairs),dispatch,program(ops),data.final);
  const x=computed?0n:BigInt(data.stash|(a<<12)|(b<<14));
  const {put,first,finishRun,sim}=runCommands(p,commands,x,diagnostic?[41,8]:undefined);
  if(computed)setup(put,a,b);
  else check(put(0,14,3,[0,2],"In","Two raw inputs",
    "Only sites 14 and 16 hold the inputs. After 40 ticks the state selects one of two recurring locations.","A · B")===String(a)+b);
  const base=cost(prefix),release=base+8*pairs;
  for(let i=0;i<2*pairs;i++){
    const t=base+1+4*i,bit=i===0?a^b:q,value=bit^(1-i%2);
    const v=put(t,3,6,[0,4,5],i%2?"Q":"¬Q",`Read site ${m?8:3}`,
      `The middle bit selects site ${m?8:3}. It carries ${i%2?"Q":"NOT Q"} = ${value}. The unused site stays high.${diagnostic&&i===0?" The comparison changes only site 8 after this tick.":""}`,
      "3 · 7 · 8");
    check(v===String(m|value)+m+((1-m)|value));
  }
  put(release,2,1,[0],"Test",poll?"Test both bits":"Release the pair",
    poll?`The program tests ${GATES[g].name} on Q = ${q} and selector M = ${m}.`:
    "A high Q causes an early report. On a low Q the selector becomes the new register.","Site 2");
  if(poll){
    check(first===(gate(g,q,m)?release+cost(data.polls[g]):null));
    if(first===null)check(!sim.cell(release+100,2));
  }else if(q)check(first===release+26);
  else{
    const t=release+50;
    check(+put(t,2,1,[0],"M","Selector becomes data",
      diagnostic?"A clear now sets this bit to zero.":"The next command computes NAND of this bit with 1.","Register")===m);
    const v=+put(t+100,2,1,[0],"Out","Read the next write","The program tests the new value at site 2.","New bit");
    check(v===(diagnostic?0:1-m)&&first===(v?t+101:null));
  }
  return finishRun({lead:computed?5050:0,comparison:base+5});
}
