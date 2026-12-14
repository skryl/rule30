// Two ordinary probe cards after a full register reset. The tape on
// the left is computed backwards once, before the first physical tick.
import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {check} from "./readback.mjs";

const code={"00":0x063f021f6e4abfbcf55309eea1n,"01":0x2664c9a35ae40a36c9902f00een,
  "10":0x9e786f515b6d507364bbd58803n,"11":0x06f8d18f3670a1fe1c4bc0bf6en,
  probe:0x0bfad8d984ea69f4602e960837n};
const tags=[0xaa1n,0x555n],mask=(1n<<104n)-1n;
const bits=(w,n=0)=>[...w.toString(2).padStart(n,"0")].reverse().join("");
const marker=bits(code.probe,104)+bits(tags[1],13);

function install(tape,address){
  let rail=[];
  for(const card of [...tape].reverse()){
    let z=(tags[0]<<104n)|code[card],a=0n,b=0n;
    for(let t=0n;t<104n;t++){
      a|=(z&1n)<<t;
      b|=(z>>1n&1n)<<t;
      z^=z>>1n|z>>2n;
    }
    const out=[...code[card].toString(2).padStart(104,"0")].map(Number);
    for(const bit of [...rail,..."10".repeat(260)].map(Number)){
      z=a|b;
      for(let shift=1n;shift<104n;shift*=2n)z^=z>>shift;
      b=a;
      a=z^(bit?mask:0n);
      out.push(Number(a&1n));
    }
    rail=out;
  }
  return row(rail.reverse().join("")+bits((58330n<<13n)|tags[address]),-rail.length,"10");
}

export function deck(p){
  if(!/^[01]{2}\/[01]{0,8}\/[01]{2}$/.test(p.word))
    throw Error("Enter a pair, up to eight test bits and another pair. Try 10/111/01 or 10//01.");
  const [first,tests,last]=p.word.split("/"),a=p.state;
  const cards=[first,"00","probe","probe",...[...tests].map(x=>"0"+x),last,"probe"];
  const t=104*(4+tests.length),end=t+104;
  const sim=packedOrbit(install(cards,a),end,-300,300);
  const s=sim.cell(11,2),other=sim.cell(220,12),hold=sim.cell(416,2);
  const pick=sim.cell(t,2),answer=sim.cell(end,2),reports=[];
  check(s===+first[a]&&sim.cell(104,2)===s&&sim.read(208,0,13)===bits(tags[0],13));
  check(other===+first[1-a]&&sim.cell(312,2)===other&&sim.cell(324,12)===(s|other));
  check(hold===((1-other)&s)&&pick===(hold&Number(!tests.includes("0")))&&answer===+last[pick]);
  for(let i=0;i<=end;i++){
    if(sim.cell(i,2)&&sim.read(i,-104,117)===marker)reports.push(i);
  }
  check(reports.join()===[...(other?[312]:[]),...(answer?[end]:[])].join());
  const events=[],stages=[],put=(...args)=>events.push(point(sim,...args));
  put(0,0,13,[2],"In","Set the address",
    "The initial address is "+a+". Zero chooses the left member of a pair. One chooses the right.","Address");
  put(8,-10,21,[20,2,0],"ALR","Read a pair",
    "The three marked cells are the address at site 10 and the left and right data at −8 and −10.","A L R");
  put(11,2,1,[0],"S","Store the selection",
    "The selected value moves into the register. Watch the same site after the clear.","Selected");
  put(104,0,13,[2],"Save","A complete register",
    "Thirteen sites now encode the selected bit. The next card writes zero without consulting the bit.","Selected");
  put(208,0,13,[2],"Zero","The register is clear",
    "All thirteen sites match the zero pattern. The two records survive outside this region.","Register");
  put(220,12,1,[0],"U","Recover the skipped bit",
    "The first probe finds the member of the initial pair that the address passed over.","Other");
  put(312,0,13,[2],"Keep","The skipped bit enters the register",
    other?"This one also completes the full 117-cell detector.":"The fixed detector stays silent at this tick.","Other");
  put(324,12,1,[0],"OR","Probe a second time",
    "The sample is the OR of both records. The register will pass this sample only if the skipped bit was zero.","S OR U");
  put(416,0,13,[2],"Test","The new address",
    "This bit is the original selection AND the complement of the other record. A zero in any following test will clear it.","Address");
  if(t>416)put(t,0,13,[2],"Pick","After the intervening tests",
    `The ${tests.length} intervening cards are complete. The address is now ${pick}.`,"Address");
  put(t+8,-10,21,[20,2,0],"AXY","Use the stored decision",
    "The register now chooses between two more bits that started farther down the same tape.","A X Y");
  put(end,0,13,[2],"Out","The final choice",
    (answer?"The detector reports at this tick. ":"No report at this tick. ")+
    (reports.length?"All reports occur at ticks "+reports.join(" and ")+".":"The detector stays silent forever."),"Result");
  for(let i=0;i<cards.length-1;i++){
    const start=i*104;
    stages.push({t:start,after:start+104,tag:i===0?"Save":i===1?"Clear":i<=3?"Probe":start===t?"Choose":"Test "+(i-3),
      reads:[[start,"Address "+sim.cell(start,2)]],result:sim.cell(start+104,2)});
  }
  return finish(sim,p,events,{span:72,center:()=>2,deck:{s,other,hold,pick,answer,reports},
    schedule:["A new register every 104 ticks",stages,"Each tile gives the literal bit at site 2 after that card finishes."]});
}
