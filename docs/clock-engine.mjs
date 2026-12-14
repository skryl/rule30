import {row} from "./engine.mjs";
import {A,B} from "./packet-engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {zeroRun,limits} from "./zero-engine.mjs";

export const modes={
  zero:["Zero test","+-"],square:["Equal counts","-."],countdown:["Countdown","++"],
  latch:["Seven commands","1452603"],loop:["Two speeds",""],four:["Four phases","2 0C 1 3C"],memory:["Read and write",""],
};
const rev=s=>[...s].reverse().join("");
const expand=s=>[...s].map(c=>c==="A"?A:B).join("");
const opNames=["Hold","Flip","Clear","Set","Add if odd","Add if even","Subtract"];
const reversePackets=p=>p.slice().reverse().map(expand).join("");
const tBit=q=>({raw:q,taps:[1],role:"Bit"});
const clock=b=>({raw:b,taps:[26],role:"Bit"});
const phase=p=>({raw:p,taps:[89,125],role:"Phase"});
const result=k=>({raw:k,taps:[8],role:"Trit"});

export function clockRun(spec,{mode="zero",word=modes[mode]?.[1],state=0,future="BP",flip=false}={}) {
  const {trit,latch,four}=spec;
  if(!Object.hasOwn(modes,mode))throw Error("Unknown clock experiment.");
  if(Object.hasOwn(limits,mode))return zeroRun(trit,mode,word,future);
  const loop=mode==="loop", memory=mode==="memory", endless=loop||memory, small=mode==="latch"||loop;
  if(!Number.isInteger(state)||state<0||state>(mode==="four"?3:1))throw Error("Unknown input state.");
  if(loop)state=1;
  if(endless)word="";
  if(!endless)flip=false;
  const tape=[],planned=[];
  const initial=small?tBit(trit.states[state*2]):phase(four.states[memory?2*state:state]);
  const start=mode==="latch"?272*word.length+236:0;
  let tick=0,site=start,edit=null;
  function point(id,label,info,pattern){
    planned.push({tick,site,id,label,info,...pattern});
  }
  function put(packet,dt,id,label,info,pattern) {
    tick+=dt;
    site+=dt-expand(packet).length;
    tape.push(packet);
    point(id,label,info,pattern);
  }
  point("Start","Initialize","Every packet and the starting register are already in the row.",initial);

  if(small){
    const ops=Object.entries(latch.ops);
    if(!loop&&!/^[0-6]{1,12}$/.test(word))throw Error("Enter 1–12 instructions using digits 0 to 6.");
    let b=state, delay=0;
    for(let i=0;i<(loop?5:1);i++){
      put(latch.write,264,"W","Write clock",`Trit ${2*b} becomes bit ${b} of the 40-cell clock.`,clock(latch.states[b]));
      for(const c of loop?"15":word){
        const [,[packet,deltas]]=ops[c];
        const change=deltas[b],dt=504+12*change;
        const old=b;
        delay+=change;
        b^=change&1;
        put(packet,dt,c,opNames[c],`Input ${old} · ${dt} ticks. ${loop?"The next packet reads this clock.":"Accumulated delay "+delay+" beats."}`,clock(latch.states[b]));
        if(loop&&flip&&i===0&&c==="1"){
          edit=[tick,site+26];
          planned.at(-1).info="Just after this sample, flip site −354. The next step now takes 504 ticks.";
          b^=1;
        }
      }
      put(latch.read,240,"R","Read back",`The restored trit ${2*b} can drive another packet.`,tBit(trit.states[2*b]));
    }
    if(!loop){
      const wait=528*word.length+504-tick;
      if(wait>0){
        tick+=wait;site-=8*(wait/12);
        point("End","Fixed-time read",`Total delay ${delay} beats. Each beat shifts the trit 20 sites.`,tBit(trit.states[2*b]));
      }
      if(site!==20*delay)throw Error("Bad displacement.");
    }
  }else{
    if(!memory&&!/^[0-9]C?( [0-9]C?){0,5}$/.test(word))
      throw Error("Use 1–6 space-separated digits. Add C for a conditional write, as in 2 1C.");
    let q=memory?2*state:state;
    const commands=memory?["0","0","0","0"]:word.split(" ");
    for(const [i,c] of commands.entries()){
      for(let k=0;k<+c[0];k++){
        q=(q+1)%4;
        put("B",12,"+1","Wait one beat","One B tile advances the phase modulo four in twelve ticks.",phase(four.states[q]));
      }

      if(memory&&flip&&i===1){
        edit=[tick,site+124];
        planned.at(-1).info=`After this sample, toggle the cell at site ${site+124}. All later reads will change.`;
        q^=2;
      }
      const b=+(q===2);
      put(four.read,912,"R","Test phase 2",`The readout is ${b}. The first sixteen cells now encode trit ${b}.`,result(four.bits[b]));
      if(c.endsWith("C")){
        q=b+1;
        put(four.conditional,804+24*b,"C","Conditional write",`Input ${b} selects ${804+24*b} ticks and phase ${q}.`,phase(four.states[q]));
      }else{
        q=b*2;
        put(four.write,864,"W","Write back",`Input ${b} selects phase ${q}. Both writes take 864 ticks.`,phase(four.states[q]));
      }
    }
  }

  const data=reversePackets(endless?tape.slice(0,loop?4:2):tape);
  const seed=endless?row(initial.raw,0,rev(data)):row(data+initial.raw,start-data.length,rev(B));
  const flips=edit?new Map([edit]):undefined;
  const sim=packedOrbit(seed,tick,site-420,start+500,flips);
  const events=planned.map(e=>{
    const raw=sim.read(e.tick,e.site,e.raw.length);
    if(e.raw!==raw)throw Error(`Bad ${e.role} at tick ${e.tick}`);
    const value=e.taps.reduce((v,p,i)=>v+(Number(raw[p])<<i),0);
    return {...e,raw,value};
  });
  const checkpoints=events.map(e=>e.tick);
  const index=t=>events.findLastIndex(e=>e.tick<=t);
  const center=t=>{
    const i=index(t),a=events[i],b=events[i+1];
    const point=e=>e.site+Math.floor(e.taps.reduce((x,y)=>x+y,0)/e.taps.length);
    if(!b)return point(a);
    return Math.round(point(a)+(point(b)-point(a))*(t-a.tick)/(b.tick-a.tick));
  };

  const regions=t=>{
    const e=events[index(t)];
    if(t!==e.tick)return [];
    return [...(flips?.has(t)?[[flips.get(t),1,"data"]]:[]),
      ...e.taps.map(i=>[e.site+i,1,"data"]),[e.site,e.raw.length,"pulse"]];
  };
  return {...sim,mode,word,state,flip,edit,events,checkpoints,index,regions,center,span:106,lead:0};
}
