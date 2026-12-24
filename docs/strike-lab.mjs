// Physical period-23 memory array, converter at 214 and k = 0.
// See research/bobbin/relay/TWENTY_THREE_STRIKE_THREE.md.
// Literal constants include only the initial cells. Bit 0 in a packed
// cone is the westernmost site, on the Z ray. No trace enters the run.
const binary=(n,width)=>n.toString(2).padStart(width,"0");
const east=binary(0x69bd30ea4f553aabd63a614c3e56d2ab9554c7987ad026a8b559aab0f21e98bf855e2aa1563n,299);
const converter=binary(0x1566662405713799833646fda04b9d78449e88d261417b874ad557939106b6e4629b0efe1369a8b9f5848e08f8ba1918eec7ad0df3162fe1e698b5b6e5546576021defd8bf498266ebb1d5b96a600e9c35349f309949a566f950a77203fdd9b129a178bd36ede5439c5d8a9a60380180ae61264f5609f60a2b87c0bc5d1bf9da0b9b8eaf63419c1689dc01db80bdf3b06459357d767bf31563181fc4c215a8326n,1281);
const tile=[
  binary(0xd37a61d49eaa7557ac74c2987cada5572aa9fb419c1689dc01db80bdf3b06459357d767bf31563181fc4c215a8326n,372),
  binary(0xd37a61d49eaa7557ac74c2987cada5572b1feb0a19fac6e4f09f551471694c445ffecd79b6906fa8e16d190e3f9d6n,372)
];
export const strikeLast=7992;

function run(bits){
  const west=tile[bits[2]].slice(-5)+tile[bits[1]]+tile[bits[0]];
  // Requested sites lie between rays -749 and -3. During each tick the
  // right dependency advances two sites through this moving frame.
  const source=west+east.slice(0,214)+converter+east.repeat(Math.ceil(2*(strikeLast+1)/299));
  let row=BigInt("0b"+Array.from(source).reverse().join(""));
  const raw=new Uint16Array(strikeLast+2);
  for(let t=0;t<raw.length;t++){
    const x=Number(row>>744n&7n),y=Number(row>>372n&7n),z=Number(row&7n);
    raw[t]=x<<6|y<<3|z;
    row^=row>>1n|row>>2n;
  }
  return raw;
}

const pins=w=>(w>>6&1)*4+(w>>3&1)*2+(w&1);
let runs,op,first;
function index(){
  if(first)return;
  runs=Array.from({length:8},(_,i)=>run(binary(i,3)));
  op=new Uint8Array(strikeLast+1);
  const times=new Int32Array(128).fill(-1);
  const masks=new Uint8Array(8);
  for(let t=0;t<=strikeLast;t++){
    let set=0;
    for(const raw of runs){
      const a=pins(raw[t]);
      masks[a]=a^pins(raw[t+1]);
      set|=1<<a;
    }
    if(set!==255)throw new Error("Missing current input");
    const g=(masks[0]>>2)+(masks[0]&2)+2*(masks[4]&2)+
      8*(masks[0]&1)+16*(masks[2]&1)+32*(masks[4]&1)+64*(masks[6]&1);
    for(let a=0;a<8;a++){
      const m=4*(g&1)+2*(g>>(1+(a>>2))&1)+(g>>(3+(a>>1))&1);
      if(m!==masks[a])throw new Error("Inconsistent three-bit gate");
    }
    op[t]=g;
    if(times[g]===-1)times[g]=t;
  }
  if(times.includes(-1))throw new Error("Incomplete gate table");
  first=times;
}

export function strikeTick(code){
  if(!Number.isInteger(code)||code<0||code>=128)throw new RangeError("Expected a seven-bit gate");
  index();
  return first[code];
}

export function strikeStep(bits,t){
  if(!/^[01]{3}$/.test(bits)||!Number.isInteger(t)||t<0||t>strikeLast)
    throw new RangeError("Expected three bits and a tick between 0 and 7992");
  index();
  const raw=runs[parseInt(bits,2)];
  const windows=[6,3,0].map(k=>Array.from({length:3},(_,i)=>raw[t]>>(k+i)&1).join(""));
  return {code:op[t],before:binary(pins(raw[t]),3),after:binary(pins(raw[t+1]),3),windows};
}

const presets=[[64,"Toffoli"],[96,"CNOT"],[48,"XOR into Z"],[0,"Hold"]];
const count=t=>t.toLocaleString("en-US");
const logical=(name,key,current)=>
  '<button type="button" data-strike-gate="'+key+'" aria-pressed="'+(current===key)+'">'+name+'</button>';

function toggles(code){
  const switches=[["X","Always"],["Y","X = 0"],["Y","X = 1"],["Z","XY = 00"],["Z","XY = 01"],["Z","XY = 10"],["Z","XY = 11"]];
  return switches.map(([pin,when],i)=>{
    const on=code>>i&1;
    return '<button type="button" data-strike-switch="'+i+'" aria-pressed="'+Boolean(on)+
      '" aria-label="Toggle '+pin+' for '+when+'">'+when+'<b>'+on+'</b></button>';
  }).join("");
}

function row(name,site,window,result){
  const cell=(bit,i)=>'<span class="strike-cell'+(bit==="1"?" on":"")+(i===0?" operand":"")+'">'+bit+'</span>';
  return '<div class="strike-line"><strong>'+name+'</strong><code>'+site+'</code>'+
    Array.from(window,cell).join("")+'<span aria-hidden="true">→</span>'+
    '<span class="strike-cell out'+(result!==window[0]?" changed":"")+'">'+result+'</span></div>';
}

export function strikeExample(bits="110",t=strikeTick(64)){
  const {code,windows,before,after}=strikeStep(bits,t);
  const name=presets.find(p=>p[0]===code)?.[1]??"Gate "+code;
  const nav=(d,label,off)=>'<button type="button" data-strike-step="'+d+'"'+(off?" disabled":"")+'>'+label+'</button>';
  const jump=presets.map(([n,label])=>logical(label,n,code)).join("");
  const inputs=Array.from({length:8},(_,i)=>binary(i,3)).map(s=>
    '<button type="button" data-strike-input="'+s+'" aria-pressed="'+(s===bits)+'">'+s+'</button>').join("");
  return '<div class="lab-copy">'+
    '<p><strong>Three bits perform 128 different gates.</strong> Each tick can flip X, use X to decide whether to flip Y, and use X and Y to decide whether to flip Z. Every combination occurs on the same three moving paths.</p>'+
    '<p>Jump to the first tick of a gate. Toffoli flips Z only when X and Y are both 1. Try changing the initial bits. The tick stays the same.</p>'+
    '<div class="lab-choices">'+jump+'</div>'+
    '<p>To find another gate, switch the conditions below. A 1 requests a flip. The controls jump to a matching tick without editing the run.</p>'+
    '<div class="strike-switches"><span>Flip X</span><span>Flip Y</span><span>Flip Z</span>'+toggles(code)+'</div>'+
    '<p>The gate order is fixed. A general computer still needs a way to select and combine operations on its own.</p>'+
    '<div class="lab-links"><a href="https://github.com/skryl/rule30/blob/main/research/bobbin/relay/TWENTY_THREE_STRIKE_THREE.md">How Lean checks every gate →</a></div></div>'+
    '<div class="lab-graphic"><div class="lab-key">Initial bits <span>X Y Z</span></div><div class="lab-grid">'+inputs+'</div>'+
    '<div class="strike-step">'+nav(-1,"← Back",!t)+'<strong class="strike-tick">Tick '+count(t)+'</strong>'+nav(1,"Next →",t===strikeLast)+'</div>'+
    '<div class="strike-line strike-legend"><span>Bit</span><span>Site</span><span>Cells now</span><span>Next</span></div>'+
    windows.map((word,i)=>row("XYZ"[i],t-5-372*i,word,after[i])).join("")+
    '<div class="lab-metrics strike-summary" role="status"><div>Gate<b>'+name+'</b></div>'+
    '<div>Current<b>'+before+'</b></div><div>Tick '+count(t+1)+'<b>'+after+'</b></div></div>'+
    '<p>Each row shows three adjacent cells. The left cell carries the bit. If either neighbor is high, the bit flips as it moves one site right. Amber marks a flip.</p></div>';
}
