import {counterReader} from "./moving-reader.mjs";

// The same CM2 convention and ordinary tag compiler as compass_abacus.py.
// Both interpreters run in the browser. No Rule 30 detector is assumed.
export const programs={
  transfer:["Transfer A → B",3,0,"DEC A 2 1\nINC B 0\nSTOP"],
  twice:["Double into B",2,0,"DEC A 3 1\nINC B 2\nINC B 0\nSTOP"],
  divide:["Halve into B",5,0,"DEC A 3 1\nDEC A 3 2\nINC B 0\nSTOP"],
  repeat:["Grow without stopping",0,0,"INC A 1\nINC B 0"],
  test:["Stop only if A is zero",1,0,"DEC A 2 1\nINC A 0\nSTOP"]
};
export const limit=4096;
export function parse(text){
  const lines=text.trim().toUpperCase().split(/\r?\n/);
  if(lines.length>128)throw Error("The browser editor supports up to 128 lines.");
  return lines.map((s,i)=>{
    const [op,c,...targets]=s.trim().split(/\s+/);
    if(op==="STOP"&&c===undefined)return ["stop"];
    if((op!=="INC"&&op!=="DEC")||!["A","B"].includes(c)||
       targets.length!==(op==="DEC"?2:1)||!targets.every(v=>/^\d{1,5}$/.test(v))){
      throw Error(`Line ${i} · Use INC A 1, DEC B 0 2 or STOP. Line numbers start at 0.`);
    }
    return [op.toLowerCase(),c.toLowerCase(),...targets.map(Number)];
  });
}

export function instruction(code,pc){return code[pc]??["stop"];}
export function step(code,s){
  const [op,key,zero,pos]=instruction(code,s.pc);
  if(op==="stop")return null;
  if(op==="inc")return {...s,pc:zero,[key]:s[key]+1n};
  return s[key]?{...s,pc:pos,[key]:s[key]-1n}:{...s,pc:zero};
}

export function execute(text,a,b){
  const code=parse(text);
  const register=n=>{
    if(!/^\d{1,64}$/.test(String(n)))throw Error("Start each register with a natural number up to 64 digits.");
    return BigInt(n);
  };
  const reader=counterReader(code,register(a),register(b),limit);
  // The independent interpreter is an oracle for the tests, never an input
  // to the Rule 30 reader. Validate every step, including the stop case.
  const {history}=reader;
  for(let i=0;i<history.length&&i<limit;i++){
    const next=step(code,history[i]),sample=history[i+1];
    if(next?.a!==sample?.a||next?.b!==sample?.b||next?.pc!==sample?.pc)
      throw Error("Moving counter read disagrees with the source.");
  }
  return {code,history,reader,table:compile(code)};
}

// At a snapshot, the queue has 2^A 3^B identical records then 10.
// The six groups route by the record count modulo 6.
export function compile(code){
  const L=4*(code.length+2),P=6*L,D="01"+"0".repeat(L-2);
  const loc=pc=>4*Math.min(pc,code.length);
  const work="1"+"0".repeat(P-1),rules=[];
  for(let r=0;r<6;r++){
    for(let pc=0;pc<=code.length;pc++){
      const [op,key,zero,pos]=instruction(code,pc);
      const q=loc(pc)+r*L;
      let factor=1,residual=0,digit=0,trailer;
      if(op==="stop")trailer="0".repeat(P-q-3)+"1";
      else{
        const prime=key==="a"?2:3;
        let dest=zero;
        if(op==="inc")digit=prime;
        else{
          digit=Number((r+1)%prime===0);
          residual=r%prime;
          if(residual)factor=prime;
          else dest=pos;
        }
        trailer="01"+"0".repeat(P+loc(dest)-q-4);
      }
      rules.push(trailer,work.repeat(digit),D.repeat(factor),D.repeat(residual)+"10");
    }
    rules.push("","","","");
  }
  return {code,P,D,loc,rules};
}


const previewLimit=240000;
function amount({a,b}){
  return a>20n||b>14n?Infinity:2**Number(a)*3**Number(b);
}

// Two actual tag sweeps. Each bit is stored once. ends[k] is the exclusive
// tail of the live interval after k pops, even when the queue grows.
export function pass(table,state){
  const {P,D,loc,rules,code}=table,phase=loc(state.pc),n=amount(state);
  if((n+1)*3*P>previewLimit)return {limited:true,phase,n};
  let input=D.repeat(n)+"10";
  const ends=[input.length],parts=[],split=input.length;
  let tail=split;
  for(let sweep=0;sweep<2;sweep++){
    const next=[];
    for(const bit of input){
      const rule=bit==="1"?rules[(phase+ends.length-1)%P]:"";
      if(rule)next.push(rule);
      ends.push(tail+=rule.length);
    }
    parts.push(input);
    input=next.join("");
  }
  const stream=parts.join("")+input,end=ends.length-1;
  function at(k){
    const i=(phase+k)%P,data=stream.slice(k,ends[k]);
    return {data,phase:i,append:data[0]==="1"?rules[i]:"",mark:data[0]==="1"&&i===P-1};
  }
  const next=step(code,state);
  if(next?at(end).phase!==loc(next.pc)||input!==D.repeat(amount(next))+"10":
    input!==""||at(end).phase!==0||at(end-1).data!=="1"||!at(end-1).mark)
    throw Error("Tag translation disagrees with the counter step.");
  return {at,split,end,phase,n,stop:!next};
}
