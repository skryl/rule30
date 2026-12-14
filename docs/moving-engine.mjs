import {evolve, row} from "./engine.mjs";

// Four ticks on nine consecutive sites leave one fully determined bit.
// For a fixed eight-bit suffix the two possible leading bits give opposite
// results. Tabulating the output for a leading zero lets us invert it.
const withZero=Uint8Array.from({length:256},(_,word)=>{
  for(let t=0;t<4;t++) word=(word>>>2)^((word>>>1)|word);
  return word&1;
});

export const PROGRAM="00101101";
export const MODES=["counter","cnot","program","three","toffoli"];
export const isTriple=mode=>mode==="three"||mode==="toffoli";
export const MAX_ROUNDS=256;

export function compileMoving(code) {
  if(typeof code!=="string" || !/^[01]*$/.test(code)) throw new Error("Expected binary commands");
  let prefix="";
  for(let i=code.length-1;i>=0;i--) {
    // A command fixes C01110. The two dummy bits on the right are
    // masked by those six sites, so the encoding is independent of XY.
    let history=(Number(code[i])<<7)|0b0111000;
    const next=Array(prefix.length);
    for(let j=prefix.length-1;j>=0;j--) {
      const bit=Number(prefix[j])^withZero[history];
      next[j]=bit;
      history=(history>>>1)|(bit<<7);
    }
    prefix=next.join("")+code[i]+"01110";
  }
  return prefix;
}

// X is the low bit even though it appears to the left of Y on the row.
export const valueOf=xy=>Number(xy[0])+2*Number(xy[1]);
export function act(xy,c) {
  const x=+xy[0], y=+xy[1];
  return String(x^!Number(c))+String(y^!x);
}

// Decode the same four taps in every seven-cell Toffoli word. Reading
// only the fifth cell would lose D when A=1 and B=0.
function decodeToffoli(word) {
  const [a,,,,p,q,r]=[...word].map(Number);
  return [a,1^q^r,p|(a&(1^q))].join("");
}

function triple(mode,bits,rounds,right) {
  if(typeof bits!=="string"||!/^[01]{3}$/.test(bits))throw new Error("Expected A, B and D");
  const tof=mode==="toffoli", [a,b,d]=bits;
  const pins=tof?[0,2,4]:[0,2,6], taps=tof?[0,4,5,6]:[0,4,8];
  const data=tof ? a+"1"+b+"0"+d+"010000" : a+"1"+b+"100"+(1-d)+"100000";
  const seed=row(data,0,tof?"0010":"0111",right);
  const sim=evolve(seed,8+4*rounds,-2*rounds-160,160);
  const events=Array.from({length:rounds+1},(_,k)=>{
    const tick=8+4*k, site=-4-2*k;
    const word=sim.read(tick,site,tof?7:9);
    const abd=tof?decodeToffoli(word):word[0]+word[4]+word[8];
    const event={k,tick,site,word,abd};
    if(!tof)event.value=valueOf(abd.slice(1));
    return event;
  });
  // These intermediate outputs are physical cells, independent of the
  // decoder. Neither these samples nor the checkpoint readings drive a row.
  const midpoints=events.slice(0,-1).map(({tick,site})=>{
    const andSite=site+(tof?1:5), xorSite=tof?null:site+2;
    return {tick:tick+2,andSite,and:sim.cell(tick+2,andSite),
      xorSite,xor:tof?null:sim.cell(tick+2,xorSite)};
  });
  const highlight=(start,length,indices)=>[
    ...indices.map(i=>[start+i,1,"data"]),[start,length,"pulse"]];
  return {...sim,mode,bits,rounds,right,edit:null,events,midpoints,pins,taps,
    checkpoints:[0,...events.map(e=>e.tick)],
    center:t=>Math.floor(data.length/2)-Math.floor(t/2)-Math.min(2,Math.floor(t/4)),
    regions(t){
      if(t===0)return highlight(0,data.length,pins);
      if(t<8||t%2)return [];
      const k=Math.floor((t-8)/4);
      if(t%4===0)return highlight(events[k].site,events[k].word.length,taps);
      const {andSite,xorSite}=midpoints[k];
      return (tof?[andSite]:[xorSite,andSite]).map(i=>[i,1,"data"]);
    },
  };
}

// A diagnostic changes one cell just after it is sampled. X2 or Y2
// changes the corresponding register bit at checkpoint 2, and Z2 changes
// the XOR site two ticks later. The ordinary run has no interventions.
export function moving({mode="counter",bits=mode==="three"?"000":mode==="toffoli"?"110":"00",rounds=8,right="0",code=PROGRAM,edit=null}={}) {
  if(!MODES.includes(mode))throw new Error("Unknown register mode");
  if(typeof right!=="string"||!/^[01]+$/.test(right))throw new Error("Expected a binary right period");
  const mixed=mode==="program";
  if(mixed){
    if(typeof code!=="string"||!/^[01]+$/.test(code))throw new Error("Expected binary commands");
    rounds=code.length;
  }
  if(!Number.isInteger(rounds)||rounds<1||rounds>MAX_ROUNDS)throw new Error(`Expected 1–${MAX_ROUNDS} commands`);
  if(isTriple(mode)){
    if(edit!==null)throw new Error("Choose three independent bits at startup");
    return triple(mode,bits,rounds,right);
  }
  if(typeof bits!=="string"||!/^[01]{2}$/.test(bits))throw new Error("Expected X and Y");
  const commands=mixed?code:(mode==="counter"?"0":"1").repeat(rounds);
  const prefix=mixed?compileMoving(code):mode==="counter"?"1110":"";
  // The left tail is indexed outwards. In increasing order it is 0100
  // for the decrementer or 1110 for the controlled flip.
  const left=mixed?"0":mode==="counter"?"0010":"0111";
  const seed=row(prefix+bits[0]+"110"+bits[1],prefix.length?-prefix.length:0,left,right);
  const changes=new Map();
  if(edit!==null){
    if(typeof edit!=="string"||!/^[XYZ]\d+$/.test(edit)||Number(edit.slice(1))>=rounds)
      throw new Error("Choose a checkpoint before the last");
    const k=Number(edit.slice(1)), target=edit[0];
    changes.set(4*k+(target==="Z"?2:0),({X:0,Y:4,Z:2})[target]-2*k);
  }
  const sim=evolve(seed,4*rounds,-2*rounds-155,155,changes);
  const checkpoints=Array.from({length:rounds+1},(_,k)=>4*k);
  const events=checkpoints.map((tick,k)=>{
    const site=k?-2*k:0;
    const word=sim.read(tick,site,5);
    const xy=word[0]+word[4];
    const command=k<rounds?sim.read(tick,site-6,6):null;
    const xor=k<rounds?sim.cell(tick+2,site+2):null;
    const flip=changes.has(tick)||changes.has(tick+2)?edit[0]:null;
    return {k,tick,site,word,xy,command,xor,flip,value:valueOf(xy)};
  });
  return {...sim,mode,bits,right,rounds,commands,edit,events,checkpoints,
    center:t=>-1-Math.floor(t/2),
    regions(t){
      if(t%4===2)return [[events[(t-2)/4].site+2,1,"data"]];
      if(t%4)return [];
      const {site,command}=events[t/4];
      return [...(command?[[site-6,6,"pulse"]]:[]),[site,5,"data"]];
    },
  };
}
