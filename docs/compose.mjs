// Two fixed input cells. The observer reads every tick and never writes
// to an ordinary orbit. Diagnostic runs change only the first capture.
import {GATES,row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {twoOutputs,compositions} from "./controller-data.mjs";

const bits=(x,n)=>[...x.toString(2).padStart(n,"0")].reverse().join("");
const check=x=>{if(!x)throw Error("A physical transfer disagreed with the circuit.");};
const labels=["101010111001011","101010111011100"];
const patches=new Map();

// Reconstruct the left clock from its final alternating row. No data
// bits or circuit results are used to choose any of these sites.
function clockPatch(limit){
  if(patches.has(limit))return patches.get(limit);
  let line=[1];
  const clock=(t,j)=>[127,192,159,16,151,92,241][j]>>((4+t)%8)&1;
  for(let t=limit+1;t>=0;t--){
    let a=clock(t,5),b=clock(t,4);
    const next=[a];
    for(const target of line.concat([0,1,0])){
      const prev=target^(a|b);
      next.push(prev);b=a;a=prev;
    }
    line=next;
  }
  line.reverse();
  for(let i=4;i>=0;i--)line.push(clock(0,i));
  patches.set(limit,line.join(""));
  return patches.get(limit);
}
function initial(p,g,h,a,b,west){
  if(p.mode==="outputs"){
    const word=0x97d|(a<<1)|(b<<7);
    const code=twoOutputs[g+16*h];
    return {seed:row("01111101"+bits(word,25)+bits(code,23),-7,"1011111"),code};
  }
  const c=compositions[g+16*h+256*west],code=c&0x3ffffff,limit=8*(c>>>26);
  const data=bits(0x7d|(a<<1)|(b<<7),8)+bits(code,26);
  const patch=clockPatch(limit);
  return {seed:row(patch+data,1-patch.length,"01"),code,limit};
}

function listen(sim,dependent){
  const events=[];
  for(let t=0;t<=sim.end;t++){
    const raw=sim.read(t,-6,15);
    if(dependent ? labels.includes(raw) : raw.startsWith("1010101110")&&raw.slice(10,12)!=="00"){
      events.push({t,bit:+raw[10]});
      if(!dependent&&events.length===13)break;
    }
  }
  check(events.length===(dependent?2:13));
  return events;
}
const truth=(g,a,b)=>(g>>(a+2*b))&1;
const gate=(g,x,y)=>GATES[g].formula.replace(/[AB]/g,c=>c==="A"?x:y);

export function compose(p){
  const dependent=p.mode==="compose";
  if(dependent?!/^[0-9A-F]\/[0-9A-F]\/[AB]$/i.test(p.word):!/^[0-9A-F]\/[0-9A-F]$/i.test(p.word))
    throw Error(dependent?"Enter G/H/A or G/H/B with hex gates, for example 6/2/A.":"Enter two hex gates separated by /, for example 6/8.");
  const [left,right,reuse]=p.word.toUpperCase().split("/");
  const g=parseInt(left,16),h=parseInt(right,16),west=+(reuse==="A");
  const a=p.state>>1,b=p.state&1;
  const {seed,code,limit}=initial(p,g,h,a,b,west);
  const full=(limit??316)+24;
  let sim=packedOrbit(seed,full,-576,576);
  const original=listen(sim,dependent),edit=[original[0].t+4,2];
  if(p.flip)sim=packedOrbit(seed,full,-576,576,new Map([edit]));
  const hits=p.flip?listen(sim,dependent):original;
  const first=hits[0],last=hits.at(-1),v=first.bit^Number(p.flip);
  const y=hits.at(-2),z=last,op=west?a:b;
  check(sim.cell(0,2)===a&&sim.cell(0,8)===b&&sim.read(4,1,2)===String(a).repeat(2));
  check(first.t===original[0].t&&first.bit===(dependent?truth(g,a,b):b));
  if(dependent){
    check(z.bit===truth(h,op,v)&&z.t+4<=limit);
  }else{
    check(hits[1].bit===1-(a&v)&&y.bit===truth(g,a,v)&&z.bit===truth(h,a,v));
  }
  for(const hit of hits){
    check(sim.cell(hit.t+4,2)===hit.bit);
    check(sim.read(hit.t+8,1,2)===String(hit===first?v:hit.bit).repeat(2));
  }
  const events=[],send=(...args)=>events.push(point(sim,...args));
  const sum=dependent&&g===6&&h===2||!dependent&&g===6&&h===8;
  const firstTitle=sum?"Sum":"First output",secondTitle=sum?"Carry":"Second output";
  const formula1=gate(g,"A",dependent?"B":"V"),formula2=gate(h,dependent?reuse:"A","V");
  const secondText=dependent?`The second gate uses ${reuse} = ${op} and the captured value V = ${v}.`:
    `Both read A = ${a} and V = ${v}. The first answer does not supply the second.`;
  send(0,1,8,[1,7],"In","Two input cells",
    `A = ${a} at site 2. B = ${b} at site 8. Program ${code.toString(16).toUpperCase()} is already in the row. ${dependent?"The clock will silence the reader after tick "+limit+".":"Watch for the transfer marker."}`,"A · B");
  send(4,1,2,[0,1],"A","A reaches both cells","The first four ticks copy A into the two register cells. All later gates use ordinary Rule 30.","Two copies");
  for(const [i,hit] of hits.entries()){
    const {t,bit}=hit;
    const label=hit===z?secondTitle:hit===y?firstTitle:i===0?"Second input":i===1?"NAND arrives":`Transfer ${i+1}`;
    const note=hit===z?`${formula2} gives ${bit}. ${secondText}`:
      hit===y?`${formula1} gives ${bit}. ${dependent?"This is the first 15-cell report. Follow site 4 to site 2.":"The twelfth transfer carries the first requested answer."}`:
      !i?"Site 4 holds the second input B. Its value will reach site 2 four ticks from now.":
      i===1?`The next transfer gives NAND(${a}, ${v}) = ${bit}.`:
      "This is another register update. Count the transfers until numbers 12 and 13 carry the two requested answers.";
    send(t,-6,dependent?15:12,[10],dependent?(i?"H":"G"):i+1,label,note,
      dependent?"Report "+(i+1):"Transfer "+(i+1));
    if(!i){
      send(t+4,2,1,[0],"V","Site 2 receives the bit",p.flip?
        `Immediately after this sample only site 2 changes from ${bit} to ${v}. The rest follows Rule 30.`:
        `The value ${bit} has traveled two sites left. Flip this cell to test which later results depend on it.`,"Capture");
      if(hits[1].t>t+8)send(t+8,1,2,[0,1],"Q","The operand is stored",
        `Both copies now read ${v}. ${p.flip?"The single change reached both sites.":"Only the initial condition has been supplied."}`,"Register");
    }
  }
  send(last.t+4,2,1,[0],"→","The last answer arrives","Site 2 now holds the final answer from site 4.","Capture");
  send(last.t+8,1,2,[0,1],"Q","The register holds two copies",dependent?
    "The same two cells have received both outputs in order. After the cutoff neither pattern ever appears again.":
    "The thirteenth transfer is complete. The register continues to make other transfers forever.","Register");
  if(dependent)send(full,-6,15,[1],"End","Both detectors stay silent",
    `The programmed clock has held site −5 high since tick ${limit+2}. Both report patterns require a zero here. The automaton continues to evolve.`,"Site −5");
  const flow={dependent,hits,y,z,g,h,reuse,limit,code,a,b,v,formula1,formula2,firstTitle,secondTitle,
    original:original.at(-1),sum};
  return finish(sim,p,events,{span:86,center:()=>1,edit,flow,comparison:z.t+8});
}
