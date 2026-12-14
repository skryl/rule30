import {row} from "./engine.mjs";
import {A,B} from "./packet-engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {finish,point} from "./program-trace.mjs";
import {banks,gate,array,taps,start,words,pulse,paths,tiles,ctrl} from "./return-data.mjs";

export const recurrent={
  paired:["Two linked gates","88","Hex pair",32,24],
  single:["Three-input gate","E8","Hex gate",32,24],
  digits:["Recurring digits","8","Launches",0],
  chain:["Selector chain","01","U and V",0],
  forward:["Return path","717171707171","Gate + bit",2,1],
  toffoli:["Countdown gate","B3","Body or exit",16,3],
  five:["Five-state switch","B","Command",5],
  tiles:["Parallel gates","7","Hex gate",4,3]
};
const reverse=text=>[...text].reverse().join("");
const bits=(n,w)=>n.toString(2).padStart(w,"0");
const little=(n,w)=>reverse(bits(n,w));

function repeated(params) {
  const {word,state,mode}=params;
  if(!/^[0-9A-F]{2}$/.test(word))throw Error("Enter exactly two hex digits.");
  const paired=mode==="paired", op=parseInt(word,16);
  const program=little(banks[+paired][op],43);
  const seed=row(little(state,5)+program);
  const sim=packedOrbit(seed,8192,8192-350,8192+350);
  const events=[];
  for(let k=0;k<=4;k++){
    const t=2048*k;
    const e=point(sim,t,t,48,[1,0],k?"R"+k:"Start",k?"Round "+k:"Load "+word,"","D Z");
    if(e.raw.slice(5)!==program)throw Error("Program failed to return.");
    const [z,d,c,b,a]=e.raw;
    e.info=k?(paired?`Read D = ${events.at(-1).value[0]} from the last round. Now D = ${d} and Z = ${z}.`:
      `The inputs ${a}${b}${c} are unchanged. Z is now ${z}.`)+" All 43 program cells have returned.":
      `Starting bits A, B, C are ${a}, ${b}, ${c}. D and Z are ${d} and ${z}. The program starts at site 5.`;
    events.push(e);
  }
  return finish(sim,params,events,{center:t=>t+20,span:74});
}

function digits(params) {
  const {word}=params;
  if(!/^(?:[1-9]|1[0-6])$/.test(word))throw Error("Enter a launch count from 1 to 16.");
  const count=Number(word),end=count*384+17;
  const seed=row(B.slice(0,14)+"0"+B.slice(15),0,reverse(B),B);
  const sim=packedOrbit(seed,end,end-380,end+380);
  const events=[point(sim,0,0,20,[14],"Start","One defect","Site 14 is the only change to a background of repeating 20-cell tiles.","Changed cell")];
  const distances=[];
  for(let k=1;k<=count;k++) {
    const t=k*384;
    let d=0;
    while(d<200&&sim.cell(t,t-1-d)===+B[19-d%20])d++;
    if(d===200)throw Error("No changed cell on this strip.");
    if(!distances.includes(d))distances.push(d);
    const i=distances.indexOf(d);
    const e=point(sim,t,t-20,20,[19-d],String(k),"Visit digit "+i,
      `Launch ${k}. The nearest change is at distance ${d}, counting from zero. Its value is ${sim.cell(t,t-1-d)}. The scan reaches digit ${i}.`,"Changed cell");
    e.digit=i;
    e.role="Digit index";
    e.value=i;
    events.push(e);
    // Resolve the two-tick write on the final visit, at the first changed tap.
    if(k===count){
      const tick=t+12*Math.floor(d/20)+gate[d%20],j=tick-1-d;
      const g=point(sim,tick,j-1,3,[1],"Gate","Read the digit","","Digit");
      g.info=`The right neighbor is ${g.raw[2]}. The next value at this site is ${g.raw[0]} XOR ${g.raw[1]}.`;
      events.push(g,point(sim,tick+1,j-1,3,[1],"Write","Write by XOR",
        `Site ${j} now holds the result. The same starting row keeps reaching new digits as the clock runs.`,"Result"));
    }
  }
  return finish(sim,params,events,{center:t=>t,span:70,distances});
}

// A period bound is known, but directly generating the required prefix
// needs only a 178-bit moving window. The two raw input sites enter last.
function chainSeed(uv,n){
  let mask=(1n<<178n)-1n, x=BigInt("0b"+reverse(start)), data=start;
  const run=(x,t)=>{while(t--)x^=(x>>1n)|(x>>2n);return x;};
  for(let i=0;i<118*n;i++){
    const b=(run(x>>117n,11)^run(x<<1n,89))&1n;
    data=b+data;
    x=((x<<1n)|b)&mask;
  }
  return row(data.slice(0,-21)+uv+data.slice(-19),-118*(n+1));
}

function chain(params) {
  const {word,flip}=params;
  if(!/^[01]{2}$/.test(word))throw Error("Supply U and V as two bits.");
  const seed=chainSeed(word,3);
  const run=edits=>packedOrbit(seed,313,-430,330,edits);
  let sim=run();
  const events=[
    point(sim,0,17,2,[0,1],"Start","Two inputs","The shared program on the left is independent of these two bits.","U V"),
    point(sim,11,11,1,[0],"S","Compute S","This is (NOT U) AND V. Each subsequent receiver uses the last output.","Selector")
  ];
  let edit=null;
  for(let k=0;k<4;k++){
    const start=11+78*k, index=-78-118*k;
    let t=start,record="";
    while(t<=start+64&&!sim.cell(t,t+index+6)){
      record+=sim.cell(t+4,t+4+index);
      t+=16;
    }
    if(t>start+64)throw Error("No crossing in this stage.");
    events.push(point(sim,t,t+index,11,[6],"R"+(k+1),"Read after "+record.length+" writes",
      `Writes ${record.split("").join(" → ")}. Offset 6 is now high. Four ticks later this receiver reports the result.`,"Arrival"));
    t+=4;
    const e=point(sim,t,t+index,5,[0],"S"+(k+1),"Result "+(k+1),
      "This low register bit controls the next encounter. It will reach the next output 78 ticks later.","Output");
    if(k===0&&flip){
      edit=[t,t+index];
      e.info="After this read, invert only this cell in a diagnostic copy. The next scheduled result changes.";
      sim=run(new Map([edit]));
    }
    events.push(e);
    if(edit){
      events.push(point(sim,t+78,t+index-40,5,[0],"Check","Check next receiver",
        "Read the same site and tick as in the ordinary run. The intervention reversed this bit. No valid later gates are assumed.","Output"));
      break;
    }
  }
  return finish(sim,params,events,{span:90,edit});
}

const packets=paths.map(w=>[...w].map(c=>tiles[+(c==="B")]).join(""));
function forward(params) {
  const {word,state,flip}=params;
  if(!/^(?:[0-9A-F][01]){1,8}$/.test(word))throw Error("Enter 1–8 pairs of one hex digit and a bit, for example 71 70.");
  const ops=word.match(/../g);
  const tape=[...ops].reverse().map(([hex,y])=>{
    const gate=parseInt(hex,16)>>>+y;
    return packets[(gate&1)|((gate>>>1)&2)];
  }).join("");
  const seed=row(tape+state+"001",-tape.length,reverse(packets[2]));
  const leg=Math.min(1,ops.length-1),edit=[312*leg+15,-144*leg-7];
  const sim=packedOrbit(seed,312*ops.length,-144*ops.length-300,300,flip?new Map([edit]):undefined);
  const events=[];
  for(let k=0;k<=ops.length;k++){
    const t=312*k,j=-144*k;
    events.push(point(sim,t,j,4,[0],k?"G"+k:"Start",k?"Gate "+ops[k-1][0]+" output":"Load the bit",
      k?`The new bit is followed by 001. Gate ${ops[k-1][0]} used argument ${ops[k-1][1]}.`:"One cell sets the starting bit. Every gate starts with this four-cell layout.","Operand"));
    if(k===ops.length)break;
    events.push(point(sim,t+14,j-8,1,[0],"C","Copy","This site holds a copy of the running bit."),
      point(sim,t+15,j-7,1,[0],"W","Write the inverse",flip&&leg===k?"Invert only this written cell after the sample. It now carries the opposite value.":"The next site to the right holds the complement."),
      point(sim,t+16,j-8,1,[0],"R","Read it back",`The bit is back at site ${j-8}. It now supplies gate ${ops[k][0]} with its first operand.`));
  }
  return finish(sim,params,events,{edit,span:64});
}

function countdown(trit,params) {
  const {word,state}=params;
  if(!/^[BE][0-8]$/.test(word))throw Error("Enter B or E followed by a count from 0 to 8.");
  const count=+word[1],mode=word[0]==="B"?"body":"exit";
  const packet=[...trit.commands.swap12[0]].map(c=>c==="A"?A:B).join("");
  const seed=row(bits(state,4)+ctrl[mode]+B.repeat(16)+packet+B.repeat(214+256*count)+trit.states[1]);
  const end=3072*(count+1);
  const sim=packedOrbit(seed,end,end-380,end+380);
  const events=[];
  for(let i=0;i<=count+1;i++){
    const t=i*3072;
    const e=point(sim,t,t,14,[0,1,2,3],i===0?"Start":"R"+i,i?"Step "+i:"Initialize","","T X A B");
    e.flag=+e.raw[13];
    if(e.flag)e.label="Exit";
    e.info=e.flag?"Site t + 13 is high. This is the exit step. The four raw data bits are on the left.":
      `Stop bit 0. There are ${count-i} positive steps left, then the exit. The ${mode} controller is loaded.`;
    events.push(e);
  }
  return finish(sim,params,events,{center:t=>t+6,span:84});
}

function five(params) {
  const {word,state}=params;
  if(!Object.hasOwn(pulse,word))throw Error("Use one instruction A, B or C.");
  const seed=row(little(pulse[word],18).padEnd(2048,"0")+little(words[state],5));
  const sim=packedOrbit(seed,1028,660,1400);
  const first=point(sim,0,2048,5,[0,1,2,3,4],"Start","State "+state,
    `Instruction ${word} occupies sites 0–17. The five-bit pulse starts 2,048 sites to its right.`,"Word");
  const near=point(sim,1014,1034,5,[0,1,2,3,4],"Meet","Before collision",
    "The pulse has crossed the blank gap. The next ten ticks apply the command.","Word");
  const out=point(sim,1028,1025,5,[0,1,2,3,4],"Out","Output","","Word");
  const next=words.indexOf(parseInt(reverse(out.raw),2));
  if(next<0)throw Error("Missing five-state result.");
  out.label="State "+next;
  out.info=`Command ${word} maps ${state} to ${next}. Compare B and C. Their initial command bits differ only at site 8.`;
  return finish(sim,params,[first,near,out],{lead:976,span:78});
}

function parallel(params) {
  const {word,state}=params;
  if(!/^[0-9A-F]$/.test(word))throw Error("Enter a hex digit from 0 to F.");
  const tile=input=>[...array].map(c=>(parseInt(c,16)>>>input)&1).join("");
  const blank=tile(0),seed=row(tile(state),0,reverse(blank),blank);
  const sim=packedOrbit(seed,57,-300,600);
  const j=taps[parseInt(word,16)];
  const events=[point(sim,0,0,232,[],"Start","Load one tile","Each site contains a constant, an input or an inverted input. All other tiles use inputs 00.","Tile")];
  events[0].value=bits(state,2);
  for(let k=0;k<4;k++){
    const t=17*k+6;
    const e=point(sim,t,t,232,[j],"R"+(k+1),"Gate "+word,
      `At offset ${j} this cell holds output ${word} for inputs ${bits(state,2)}. All sixteen gates are present at distinct offsets.`,"Output");
    e.all=taps.map(i=>e.raw[i]).join("");
    events.push(e);
  }
  return finish(sim,params,events,{center:t=>t+j,span:104});
}

export function returnRun(trit,params) {
  switch(params.mode){
    case "paired":case "single":return repeated(params);
    case "digits":return digits(params);
    case "chain":return chain(params);
    case "forward":return forward(params);
    case "toffoli":return countdown(trit,params);
    case "five":return five(params);
    case "tiles":return parallel(params);
    default:throw Error("Unknown program.");
  }
}
