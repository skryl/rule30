// Four finite patches on the same western carrier. One point of the
// difference diagram is a comparison of two independent Rule 30 runs.
export const bankLast=95;
const radius=bankLast+1,mid=2*radius;
const patch=0x42fd60f56377f6daf2ecc4c022a0a2n;
const rows=new Map();

function history(q,r){
  const key=2*q+r;
  if(rows.has(key))return rows.get(key);
  const bits=patch|(BigInt(q)<<29n)|(BigInt(r)<<117n);
  const first=Uint8Array.from({length:2*mid+1},(_,i)=>{
    const j=118+i-mid;
    if(j<=0)return (0xc5b27e>>>((j%28+28)%28))&1;
    return j>119?0:Number((bits>>BigInt(j-1))&1n);
  });
  const a=[first];
  for(let t=1;t<=radius;t++){
    const old=a[t-1],next=new Uint8Array(first.length);
    for(let i=t;i<next.length-t;i++)next[i]=old[i-1]^(old[i]|old[i+1]);
    a.push(next);
  }
  rows.set(key,a);
  return a;
}

export function bankStep(q,t){
  if((q!==0&&q!==1)||!Number.isInteger(t)||t<0||t>bankLast)
    throw new RangeError("Expected a bit and a tick from 0 to "+bankLast);
  const cases=[0,1].map(r=>{
    const states=history(q,r),j=mid-t-1;
    return {r,window:states[t].slice(j-1,j+2).join(""),
      west:states[t+1][j],east:states[t+1][mid+t+1]};
  });
  return {west:117-t,east:119+t,cases};
}

const field=new Map();
function diagram(q,t){
  if(!field.has(q)){
    const left=history(q,0),right=history(q,1);
    let d="";
    for(let u=0;u<=radius;u++){
      for(let j=-u;j<=u;j++){
        if(left[u][mid+j]!==right[u][mid+j])d+="M"+(radius+j)+" "+u+"h1";
      }
    }
    field.set(q,d);
  }
  const w=radius-t-.5,e=radius+t+1.5,y=t+1;
  const match=history(q,0)[y][mid-y]===history(q,1)[y][mid-y];
  return '<svg class="bank-field" viewBox="-4 -4 201 105" role="img" aria-label="The cells where changing R changes the answer, from tick zero at the top to tick 96 at the bottom. The rings mark both copies at tick '+y+'.">'+
    '<path fill="#101f28" d="M96.5 0L.5 96H192.5Z"/>'+
    '<path stroke="#56bebb" fill="none" stroke-width=".86" d="'+field.get(q)+'"/>'+
    '<path stroke="#ffc579" stroke-dasharray="2 1.5" stroke-width=".6" d="M0 45H193"/>'+
    '<path stroke="#e3f4ff" stroke-width=".7" d="M'+w+' '+y+'H'+e+'"/>'+
    '<g stroke="#f0fffa" stroke-width=".9"><circle cx="'+w+'" cy="'+y+'" r="2.1" fill="'+(match?"#e99842":"#1c807d")+'"/>'+
    '<circle cx="'+e+'" cy="'+y+'" r="2.1" fill="#1c807d"/></g></svg>';
}

const button=(name,value,body,active)=>'<button type="button" data-bank-'+name+'="'+value+'" aria-pressed="'+active+'">'+body+'</button>';
const step=(d,body,off)=>'<button type="button" data-bank-step="'+d+'"'+(off?" disabled":"")+'>'+body+'</button>';
function bit(b,mark=""){
  return '<span class="bank-cell'+(+b?" high":"")+mark+'">'+b+'</span>';
}

export function bankExample(q=0,t=44){
  const {west,east,cases}=bankStep(q,t);
  const same=cases[0].west===cases[1].west;
  const result=same?"Same":"Different";
  const eastResult=cases[0].east===cases[1].east?"Same":"Different";
  const inspect=t<44?"The western readings still differ. The first possible contact with Q comes at tick 44.":
    t===44?(q?"The center is 0, so the right bit decides the OR. The western readings stay different.":
      "The center is 1, so the OR is 1 for either right bit. Both western outputs become 0.") :
    same?"Changing R no longer changes the western copy. The eastern copy still distinguishes the two runs.":
      "Both copies still distinguish the two runs. Their values can flip as they travel.";
  const line=({r,window,west,east})=>'<div class="bank-line"><strong>R = '+r+'</strong>'+
    bit(window[0])+bit(window[1],t===44?" guard":"")+bit(window[2])+
    '<span aria-hidden="true">→</span>'+bit(west,same?" equal":"")+bit(east)+'</div>';
  return '<div class="lab-copy"><p><strong>Can a bit erase a distant memory?</strong> Start Q at site 30 and R at 118. Run two rows that differ only in R. Change Q to switch both starting rows together.</p>'+
    '<div class="lab-choices bank-choices">'+button("q",0,"Q = 0 · erase",q===0)+button("q",1,"Q = 1 · keep",q===1)+'</div>'+
    '<p>The copies of R move one cell per tick in opposite directions. At tick 45, the western copy becomes Q AND NOT R. With Q low, it loses the distinction forever. The eastern copy always keeps it.</p>'+
    '<div class="bank-map"><div class="lab-key">Where R makes a difference <span>Tick 0 ↓ 96</span></div>'+diagram(q,t)+
    '<div class="lab-key"><b>← West</b><span>Dashed line at 45</span><b>East →</b></div></div>'+
    '<div class="lab-links"><a href="https://github.com/skryl/rule30/blob/main/research/coupler/stripe_bank/WINDOW.md">Why the decision lasts →</a></div></div>'+
    '<div class="lab-graphic"><div class="lab-key">One Rule 30 update <span>Q = '+q+'</span></div>'+
    '<div class="strike-step bank-step">'+step(-1,"Back",t===0)+'<strong class="bank-tick">Tick '+t+' → '+(t+1)+'</strong>'+step(1,"Next",t===bankLast)+'</div>'+
    '<div class="lab-choices bank-jumps">'+[[0,"Start"],[43,"Before"],[44,"Decide"],[95,"Later"]].map(([i,s])=>button("jump",i,s,t===i)).join("")+'</div>'+
    '<div class="bank-table"><div class="bank-line bank-title"><span>Input</span><span>West neighbors</span><span></span><b>West</b><b>East</b></div>'+
    '<div class="bank-line bank-locations"><span>Site</span><span>'+(west-1)+'</span><span>'+west+'</span><span>'+(west+1)+'</span><span></span><span>'+west+'</span><span>'+east+'</span></div>'+
    cases.map(line).join("")+'</div>'+
    '<p class="bank-note">Apply left XOR (center OR right) to get the west output. The east column is a separate reading on the same row.</p>'+
    '<div class="lab-metrics bank-results" aria-live="polite"><span>West at '+(t+1)+'<b>'+result+'</b></span><span>East at '+(t+1)+'<b>'+eastResult+'</b></span></div>'+
    '<p>'+inspect+'</p></div>';
}
