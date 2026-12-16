// One immutable Rule 30 row per loaded program. In the frame moving one
// site right per tick the update is y[j] = x[j] XOR (x[j+1] OR x[j+2]).
// Rule30.HiddenTile.idle allows any ordering of these 26-cell tiles.
// We verify every seam and the return to phase zero before using the cache.
const tiles=[0x1ca53f4,0x2ca53f4],mask=(1<<26)-1;
const bit=(x,j)=>x>>>j&1;
const next=(x,y)=>{
  const p=x|((y&3)<<26);
  return (p^(p>>>1|p>>>2))&mask;
};
const cycle=[tiles];
for(let i=0;i<17;i++){
  const [a,b]=cycle[i],x=next(a,a),y=next(b,b);
  if(x!==next(a,b)||y!==next(b,a))throw Error("Tile seam failed.");
  cycle.push([x,y]);
}
if(cycle[17].some((x,i)=>x!==tiles[i]))throw Error("Tile did not return.");

export function memory(data){
  if(!/^[01]*$/.test(data))throw Error("Expected a binary program image.");
  const raw=(tile,t,j)=>bit(cycle[t%17][data[tile]??0],j);
  function cell(t,x){
    const q=x-t,i=Math.floor(q/26);
    return raw(i,t,q-26*i);
  }
  function probe(name,turn,tile,phase,tap){
    const tick=17*turn+phase,site=tick+26*tile+tap;
    return {name,turn,tile,phase,tap,tick,site,value:cell(tick,site)};
  }
  return {raw,cell,probe,data};
}

// A queue of addresses. Each item names one moving tile on the same row.
// Its value is sampled afresh on return. There is no write to the row.
// At phase 6 tap 19 is the tile's bit. The phase-12 tap is 18 for
// active writes and 16 (constant low) for a suppressed write.
export function tagReader(word,rules,first=0){
  const rom=memory(word+rules.join("")),queue=Array.from(word,(_,j)=>j);
  let pos=word.length;
  const starts=rules.map(r=>{const j=pos;pos+=r.length;return j;});
  const phase=k=>(first+k)%rules.length;
  const head=k=>rom.raw(queue[k],17*k+6,19);
  const read=(i,k)=>rom.raw(i,17*k+12,18);
  const initial=Array.from(word,(_,i)=>rom.raw(i,0,25)).join("");
  let cursor=0;
  function advance(k){
    if(k!==cursor||k>=queue.length)throw Error("Invalid tag command.");
    const h=head(k),p=phase(k),start=starts[p],size=h?rules[p].length:0;
    let output="";
    for(let i=start;i<start+size;i++){
      queue.push(i);
      output+=read(i,k);
    }
    cursor++;
    return {head:String(h),output};
  }
  function observe(k,width){
    const p=phase(k),list=[];
    if(width>0){
      list.push(rom.probe("Head",k,queue[k],6,19));
      const n=rules[p].length;
      if(n){
        const h=list[0].value;
        for(let j=0;j<n;j++)list.push(rom.probe((h?"Write ":"Masked ")+(j+1),k,starts[p]+j,12,h?18:16));
      }
    }else{
      // Empty is detected by the external queue, never inferred from this bit.
      list.push(rom.probe("Idle tile",k,-1,6,19));
    }
    return {rom,list};
  }
  return {rom,initial,advance,observe};
}

const digits=(n,width)=>BigInt(n).toString(2).padStart(width,"0");
const size=37; // stop, decrement, B, and two unsigned 17-bit targets
const encode=([op,key,x,y])=>[+(op==="stop"),+(op==="dec"),+(key==="b"),
  digits(x??0,17),digits(y??0,17)].join("");

// The moving reader retains a binary address choice per register bit.
// At phase 6 the original bit is at 19, its inverse at 20. At phase 12
// these reappear at 18 and 17. The prior carry selects the sum/difference
// tap. Carry and borrow come from the literal old bit or its complement.
// The browser selects addresses, propagates carries, and follows jumps.
export function counterReader(code,a,b,limit){
  const width=Math.max((a+BigInt(limit)+1n).toString(2).length,
    (b+BigInt(limit)+1n).toString(2).length);
  const program=[...code,["stop"]].map(encode).join("");
  const addr={a:program.length,b:program.length+width};
  const binary=v=>Array.from(digits(v,width)).reverse().join("");
  const rom=memory(program+binary(a)+binary(b));
  const start={a:new Uint8Array(width),b:new Uint8Array(width),pc:0};
  const states=[],history=[];
  function value(refs,key,turn){
    let s="";
    for(let i=width-1;i>=0;i--)s+=rom.raw(addr[key]+i,17*turn+6,refs[key][i]?20:19);
    return BigInt("0b"+s);
  }
  function visit(r,k,list){
    const base=k*(width+1),offset=Math.min(r.pc,code.length)*size;
    function field(i,n){
      let v=0;
      for(let j=i;j<i+n;j++)v=v*2+rom.raw(offset+j,base*17+6,19);
      return v;
    }
    const stop=field(0,1);
    if(list)list.push(rom.probe("Stop bit",base,offset,6,19));
    if(stop)return null;
    const dec=field(1,1),key=field(2,1)?"b":"a";
    if(list)list.push(rom.probe("Decrement",base,offset+1,6,19),rom.probe("Select B",base,offset+2,6,19));
    // Fetch both targets with the opcode, before visiting register bits.
    const ordinary=field(3,17),nonzero=field(20,17);
    const dest=new Uint8Array(width);
    let carry=1;
    for(let i=0;i<width;i++){
      const turn=base+1+i,tile=addr[key]+i,inv=r[key][i];
      // A carry toggles the address. Values come from the orbit at the
      // new address, including on the next visit to the same bit.
      dest[i]=inv^carry;
      const carryTap=carry?(inv^dec?17:18):16;
      if(list)list.push(rom.probe("Bit "+i+" in",turn,tile,6,inv?20:19),
        rom.probe("Bit "+i+" out",turn,tile,12,dest[i]?17:18),
        rom.probe((dec?"Borrow ":"Carry ")+i,turn,tile,12,carryTap));
      carry=rom.raw(tile,turn*17+12,carryTap);
    }
    if(!dec&&carry)throw Error("Counter preview overflow.");
    // A borrow out means the decremented input was zero. Retain its
    // original addresses and follow the zero target.
    const zero=dec&&carry,pc=dec&&!zero?nonzero:ordinary;
    if(list){
      const start=dec&&!zero?20:3;
      for(let j=0;j<17;j++)list.push(rom.probe("Jump bit "+j,base,offset+start+16-j,6,19));
    }
    return {...r,[key]:zero?r[key]:dest,pc};
  }
  let state=start;
  for(let i=0;i<=limit;i++){
    const turn=i*(width+1);
    states.push(state);
    history.push({a:value(state,"a",turn),b:value(state,"b",turn),pc:state.pc});
    if(i===limit)break;
    state=visit(state,i);
    if(!state)break;
  }
  function observe(i){
    const list=[];
    visit(states[i],i,list);
    return {rom,list};
  }
  return {rom,history,observe,width};
}

export const cols=49,mid=24;

// Time runs down. Start with the exact row at this multiple of 17,
// then evolve a complete dependency cone with ordinary Rule 30.
export function traceWindow(rom,sample){
  const start=17*sample.turn,left=sample.site-mid;
  let a=Uint8Array.from({length:cols+34},(_,i)=>rom.cell(start,left-17+i));
  const rows=[];
  for(let t=0;t<=17;t++){
    rows.push(a.slice(17-t,17-t+cols));
    const b=new Uint8Array(a.length-2);
    for(let j=0;j<b.length;j++)b[j]=a[j]^(a[j+1]|a[j+2]);
    a=b;
  }
  if(rows[sample.phase][mid]!==sample.value)throw Error("Raw Rule 30 window disagrees with the sampled cell.");
  return {rows,start,left};
}
