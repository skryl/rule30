// The literal pair loader and 43-turn instructions in TwoNinePortProgram.
// Every output here is decoded from the orbit, including the initial packet.
import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";

const key=[[288470],[332238,288470,288470],[240558,288470,288470,288470],[280053,288470,288470,288470]];
const plans={
  idle:["1100010100100100100101000","1100010100100100100101000"],
  inc:["0101001000010001010100011","0100001001001010001101001"],
  sub:["00000000000011100001010001100","110101100011001010101"],
  dec:["0130330001100200000200","002020100111200012000"],
  branch:["33030030100000001311","300000300130201000302"],
  move:["03020313010000010120","10000310001000300330100"],
  ifZero:["0001100000100101010001110","0100000110000101000110011"],
  ifNonzero:["1000100010000011001001011","0100000101000010011001011"],
  carry:["030001302000012330000","0300013300003131200"],
  carryOne:["033102000130030303","0300110320200010023"],
  swap:["0000010100001000001000001000010","0000010100001000001000001000010"],
  packed:["101000110111011100001","0010000111010100010001010"],
  fill:["00212030200322020","0030200230003022020"],
};
const widths=[12,11,13,13,13,14,12,11,13];
const packets=[2254,1428,8026,6584,568,8552,2104,1848,2024];
const labels=[4,6,0,5,3,1,8,2,7];
const pins=[2,5,7,4], taps=[4,5,8,9];
const raw=(n,sites)=>sites.map(k=>(n>>k)&1).join("");
const addresses=packets.map(w=>raw(w,taps));
export const nineDefault="move,move,branch,swap,inc.Y";
export const nineMax=8;
const names={
  idle:"Wait",inc:"Increment A",sub:"Subtract 1 from A",dec:"Decrement A",branch:"Branch on A",
  move:"Move A → B",ifZero:"A = 0 → B + 1",ifNonzero:"A > 0 → B + 1",
  carry:"Add A + B",carryOne:"Add A + B + 1",swap:"Swap A and B",packed:"Count with A low",fill:"Copy A → B",
};
export const nineOptions=Object.fromEntries(Object.entries(names).flatMap(([op,name])=>
  [false,true].map(y=>[op+(y?".Y":""),name.replace(/\b[AB]\b/g,c=>(c==="A")!==y?"X":"Y")])));
export function nineValid(program){
  if(typeof program!=="string"||program.length>120)return false;
  const ops=program.split(",");
  return ops.length<=nineMax&&ops.every(op=>Object.hasOwn(nineOptions,op));
}

// A 19-bit command advances the moving frame by 13 ticks. Invert its
// effect on the as-yet unread western prefix, rightmost bit first.
function install(ops,x,y){
  const tape=key[1].slice();
  for(const op of ops){
    const [name,which]=op.split(".");
    for(const k of plans[name][Number(which==="Y")])tape.push(...key[k]);
  }
  const size=19*tape.length;
  const bits=new Uint8Array(size+13);
  let n=0;
  for(let i=tape.length-1;i>=0;i--){
    let w=tape[i];
    const edge=[];
    for(let j=0;j<13;j++){
      edge.push(w&3);
      w^=(w>>>1)|(w>>>2);
    }
    for(let j=12;j>=0;j--){
      let pair=edge[j];
      for(let h=n-1;h>=0;h--){
        bits[h]^=Number(pair!==0);
        pair=((pair&1)<<1)|bits[h];
      }
    }
    for(let j=0;j<19;j++)bits[n++]=(tape[i]>>j)&1;
  }
  const data=4936+4*(x&1)+32*(x>>1)+128*(y&1)+16*(y>>1);
  for(let i=0;i<13;i++)bits[n++]=(data>>i)&1;
  return row(bits.join(""),-size);
}

function decode(sim,index,op){
  const t=39+559*index,origin=-18-258*index;
  const sites=taps.map(j=>origin+j);
  const bits=sites.map(j=>sim.cell(t,j)).join("");
  const packet=addresses.indexOf(bits);
  if(packet<0||sim.read(t,origin,widths[packet])!==packets[packet].toString(2).padStart(widths[packet],"0").split("").reverse().join(""))
    throw Error("Invalid nine-state packet.");
  const pair=labels.indexOf(packet);
  return {t,op,origin,sites,bits,packet,x:pair%3,y:Math.floor(pair/3)};
}

export function nineCounter(x,y,program=nineDefault){
  if(![x,y].every(a=>Number.isInteger(a)&&a>=0&&a<3))throw Error("Use two trits from 0 to 2.");
  if(!nineValid(program))throw Error("Unknown instruction or invalid program length.");
  const ops=program.split(",");
  const seed=install(ops,x,y);
  const end=39+559*ops.length;
  const sim=packedOrbit(seed,end,-18-258*ops.length-480,480);
  const records=["load",...ops].map((op,i)=>decode(sim,i,op));
  const start={t:0,sites:pins,bits:pins.map(j=>sim.cell(0,j)).join(""),x,y};
  const reads=[start,...records];
  const sample=t=>reads.findLast(r=>r.t<=t);
  return {...sim,mode:"nine",x,y,edit:"none",program,records,sample,turn:39,siteAxis:true,
    checkpoints:reads.map(r=>r.t),pauseAtSamples:540,
    center:t=>6-Math.floor(6*t/13),
    regions:t=>t===0?pins.map(j=>[j,1,"pulse"]):t%559===39?sample(t).sites.map(j=>[j,1,"data"]):[]};
}
