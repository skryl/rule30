// Literal digits in their moving frame, low digit on ray 24.
import {row} from "./engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {check} from "./readback.mjs";

const twice={
  width:404,step:264,base:1,dates:[196,204,216],
  head:0x2000404452949652n,
  packet:0xd9652d965259496525949652d9652d9652594b65949652594b65949652d96525949652594b659496525949652d96525949652n
};
const four={
  width:500,step:324,base:2,dates:[552,558,570,582,594],
  head:0x3eac2000404452949652n,
  timer:0xd9652d9652594965259496525949652594b65949652d9652d9652594b6594b6594b65949652d9652594965259496525949652d96525949652n,
  packet:0xd9652d96525949652594965259496525949652d9652d9652d96525949652594b65949652d9652d9652594b65949652594b659496525949652d96525949652n
};

function seedOf(r,bits){
  let raw=r.head|BigInt(bits[0])<<24n;
  if(r===four)raw=raw<<452n|r.timer|BigInt(bits[1])<<327n;
  for(const b of bits.slice(r.base))raw=raw<<BigInt(r.width)|r.packet|BigInt(b)<<123n;
  const left=r.packet.toString(2).padStart(r.width,"0");
  return row([...raw.toString(2)].reverse().join(""),-r.width*(bits.length-r.base)-(r===four?452:0),left);
}

export function subtract(p){
  const many=p.mode==="fourpass",r=many?four:twice;
  const size=p.word.length;
  if(size<r.base||!/^[01]{1,12}$/.test(p.word))throw Error(`Enter ${r.base}–12 binary digits with the low digit on the right.`);
  const bits=[...p.word].reverse().map(Number),seed=seedOf(r,bits);
  const rays=bits.map((_,i)=>i===0?24:many?(i===1?-125:-829-500*(i-2)):-281-404*(i-1));
  const edit=many?[108,-17]:[1,25];
  const end=r.dates.at(-1)+r.step*Math.max(0,size-1-r.base);
  const sim=packedOrbit(seed,end,seed.start-560,1320,p.flip?new Map([edit]):undefined);
  const records=[];
  function get(i,t){
    const site=rays[i]+t,bit=sim.cell(t,site);
    records.push([t,site,String(bit)]);
    return bit;
  }
  const input=bits.map((b,i)=>get(i,0)).reverse().join("");
  check(input===p.word);
  const events=[point(sim,0,24,1,[0],"In","Load the binary word",
    `The highlighted cell holds the lowest bit. The other digits are in separate cells to its left. All reads follow those same sites one step right per tick.`,"Input")];
  events[0].value=input;
  if(many){
    for(let j=0;j<5;j++){
      const t=100+8*j,low=get(1,t)+""+get(0,t);
      const e=point(sim,t,t-125,1,[0],"L"+j,"Two low digits cycle",
        `The high digit here and another bit 149 sites to the right read ${low}. `+
        (j===1?(p.flip?"A diagnostic copy changes this site just after the sample.":"This new digit can change when the borrow reaches higher digits."):"These two bits determine which of the four subtractions reaches the higher digits."),"Low pair");
      e.value=low;events.push(e);
    }
  }else{
    events.push(point(sim,1,25,1,[0],"L","The low bit is inverted",
      "This physical write determines which of the two subtractions needs a borrow from the rest of the word. A diagnostic copy can flip it after this sample.","Low write"));
  }

  const rows=r.dates.map((_,i)=>({label:i?"−"+i:"x",digits:Array(size)}));
  for(let k=0;k<Math.max(1,size-r.base);k++){
    const last=Math.min(size-1,r.base+k);
    for(const [i,date] of r.dates.entries()){
      const t=date+k*r.step,site=rays[last]+t;
      const part=rows[i].digits;
      for(let j=k?last:0;j<=last;j++)part[size-1-j]={t,bit:get(j,t),site:rays[j]+t};
      const value=Array.from(part,d=>d?.bit??"·").join("");
      const e=point(sim,t,site,1,[0],rows[i].label,
        i?`Read subtraction ${i}`:"Recover input digits",
        `At tick ${t}, the highlighted digit on ray ${rays[last]} reads ${part[size-1-last].bit}. `+
        (last===size-1?`The collected word is ${value}.`:"Dots are digits that have yet to be sampled."),"Collected");
      e.value=value;events.push(e);
    }
  }
  if(!p.flip)rows.forEach(({digits},i)=>check(parseInt(digits.map(d=>d.bit).join(""),2)===((parseInt(input,2)-i)&((1<<size)-1))));
  return finish(sim,p,events,{span:88,edit,comparison:many?116:204,minus:{rows,input,records,many}});
}

export function minusPanel(s){
  const {rows,input}=s.minus;
  return `<div class="row spread"><h3>Input <b>${input}</b></h3><span></span></div>
    <div class="j-words" style="--places:${input.length}">${rows.map(({label,digits})=>
      `<strong>${label}</strong>${digits.map(({t,site})=>`<button data-pass="${t}" title="Site ${site} at tick ${t}">·</button>`).join("")}`).join("")}</div>
    <small>Choose a digit to see its read time. Each column follows one moving cell. Larger words here combine samples from several ticks.</small>`;
}
export function updateMinus(panel,s,t){
  const {rows,input}=s.minus;
  let done=0;
  panel.querySelectorAll(".j-words button").forEach((el,i)=>{
    const digit=rows[Math.floor(i/input.length)].digits[i%input.length];
    el.setAttribute("aria-current",digit.t===t?"step":"false");
    el.textContent=digit.t<=t?digit.bit:"·";
    done+=Number(digit.t<=t);
  });
  panel.querySelector(".row span").textContent=done+" / "+(input.length*rows.length)+" reads";
}
