// The leftmost 1 of the padded seed evolves in isolation here. The
// gap is at least 122,880 sites, so even the outermost displayed cells
// have the same ancestors as in the full eight-rule construction.
const words=["01101001101000","110101010111111"];
const last=753,zero=last+16,size=2*zero+1;
let rows,positions;
function prepare(){
  if(positions)return;
  rows=[new Uint8Array(size)];
  rows[0][zero]=1;
  for(let t=1;t<=last;t++){
    const x=rows[t-1],y=new Uint8Array(size);
    for(let i=zero-t;i<=zero+t;i++)y[i]=x[i-1]^(x[i]|x[i+1]);
    rows.push(y);
  }
  positions=words.map(w=>new Int32Array(2**w.length).fill(-1));
  const columns=new Uint16Array(size);
  for(let t=0;t<=last;t++){
    let line=0;
    for(let i=0;i<size;i++){
      const b=rows[t][i];
      line=((line<<1)|b)&16383;
      columns[i]=((columns[i]<<1)|b)&32767;
      if(t<=491&&i>=13&&positions[0][line]<0)positions[0][line]=t*size+i-13;
      if(t>=14&&positions[1][columns[i]]<0)positions[1][columns[i]]=(t-14)*size+i;
    }
  }
}
export function witness(word){
  const axis=word.length-14;
  if((axis!==0&&axis!==1)||/[^01]/.test(word))throw Error("Use 14 or 15 bits");
  prepare();
  const at=positions[axis][parseInt(word,2)];
  if(at<0)throw Error("Word is missing");
  const t=Math.floor(at/size),i=at%size-zero;
  const sample=Array.from(word,(_,k)=>rows[t+axis*k][i+zero+(1-axis)*k]).join("");
  return {t,i,sample};
}
export function signals(){
  return `<details class="short-signals">
    <summary>Why a fixed halt word fails on these seeds</summary>
    <div class="signal-layout">
      <div><p>Cook’s <a class="source" href="https://arxiv.org/pdf/0906.3248#page=1">Rule 110 construction</a> detects one 14-bit word anywhere in a row, or a 15-tick sequence at one cell. Either one certifies a halt.</p>
      <p>On the original Rule 30 queue, every finite collision reappears on every other input to the same table. On the width-based encoding, the added 1 produces <strong>all 16,384 row words and all 32,768 time sequences</strong> of those lengths before the rest of the seed can reach it. They appear even on infinite loops.</p>
      <p>A longer signal on the padded seed or a different encoding remains possible. <a class="source" href="./rule30-proof.pdf#page=6">Read the comparison →</a></p></div>
      <div class="signal-study">
        <label for="signal-word">Try any short halt signal</label>
        <div class="bb-options"><button type="button" data-signal="0">Cook’s row</button><button type="button" data-signal="1">Cook’s column</button></div>
        <input id="signal-word" value="${words[0]}" maxlength="15" inputmode="numeric" spellcheck="false" autocomplete="off" aria-describedby="signal-help">
        <div id="signal-help">Try any 14 bits across a row or 15 bits down a column.</div>
        <div id="signal-bits" aria-hidden="true"></div>
        <p id="signal-answer" role="status"></p>
      </div>
    </div>
  </details>`;
}

export function mountSignals(root){
  const view=root.querySelector(".short-signals");
  const el=id=>view.querySelector("#signal-"+id);
  function render(){
    const w=el("word").value;
    const ok=/^[01]{14,15}$/.test(w);
    el("word").setAttribute("aria-invalid",String(!ok));
    for(const btn of view.querySelectorAll("[data-signal]"))
      btn.setAttribute("aria-pressed",String(words[+btn.dataset.signal]===w));
    el("bits").replaceChildren();
    if(!ok){el("answer").textContent="Enter exactly 14 or 15 zeros and ones.";return;}
    const {t,i,sample}=witness(w);
    el("bits").innerHTML=Array.from(sample,b=>'<i data-bit="'+b+'">'+b+'</i>').join("");
    const position=i<0?(-i)+" left of the marker":i>0?i+" right of the marker":"at the marker";
    el("answer").textContent=w.length===14?
      "At tick "+t+", read 14 cells to the right, starting "+position+".":
      "At the cell "+position+", read ticks "+t+" through "+(t+14)+".";
  }
  view.ontoggle=()=>{if(view.open)render();};
  el("word").oninput=render;
  for(const btn of view.querySelectorAll("[data-signal]"))btn.onclick=()=>{el("word").value=words[+btn.dataset.signal];render();};
}
