import {signals,mountSignals} from "./short-signals.mjs";
import {examplesFor,attachExamples} from "./research-lab.mjs";
import {counterRevision} from "./two-counter-notes.mjs";
import {photograph} from "./snapshot.mjs";
import {approaches,proof,proofRevision,currentRevision} from "./research.mjs";

const home="https://github.com/skryl/rule30";
const size=route=>route.groups.reduce((sum,[,entries])=>sum+entries.length,0);
const total=approaches.reduce((n,route)=>n+size(route),0);
const rank=i=>String(i+1).padStart(2,"0");
const routeLink=id=>"#proof?route="+id;

function result([title,note,ref,demo]){
  return `<details class="proof-item" data-module="${ref[0]}" data-theorem="${ref[1]}">
    <summary><span class="box done" aria-hidden="true">✓</span>${title}</summary>
    <div><p>${note}</p>${proof(...ref)}${demo?'<a class="source" href="#'+demo+'">Run it →</a>':""}</div>
  </details>`;
}

function topic([name,entries]){
  return `<details class="proof-topic">
    <summary><span>${name}</span><span class="proof-count">${entries.length}</span></summary>
    <div class="checklist">${entries.map(result).join("")}</div>
  </details>`;
}

function comparison(){
  return `<div class="pulse-comparison">
    <span>Eight rules · current-row test</span>
    <a href="#simulator?computer=eight&study=current-row">Compare a match and a miss →</a>
    <a href="#simulator?computer=bobbin&study=feedback">Trace a five-rule write →</a>
  </div><div class="pulse-comparison">
    <span>Eight rules · fixed halt detector for parity</span>
    <a href="#simulator?computer=eight&run=parity&t=312">Read the generated bit →</a>
    <a href="#simulator?computer=eight&run=even">Compare the surviving queue →</a>
  </div><div class="pulse-comparison">
    <span>Eight rules · generated flag on a running queue</span>
    <a href="#simulator?computer=eight&run=flag&t=2871">See the first flag →</a>
    <a href="#simulator?computer=eight&run=late&t=16702">Start listening late →</a>
  </div><div class="pulse-comparison">
    <span>Eight rules · external reader</span>
    <a href="#simulator?computer=universal">Program two counters →</a>
    <a href="#simulator?computer=eight&run=track&k=141">Watch phase 5 write P →</a>
  </div><div class="pulse-comparison">
    <span>Five rules · test the scope of the alarm</span>
    <a href="#simulator?computer=bobbin">Follow a generated high →</a>
    <a href="#simulator?computer=bobbin&run=x&t=402">See the false alarm →</a>
  </div><div class="pulse-comparison">
    <span>One tag program, one changing input cell</span>
    <a href="#circuits?demo=growth&mode=fourtag&word=10&t=208611">10 · generated head returns →</a>
    <a href="#circuits?demo=growth&mode=fourtag&word=00&t=76353">00 · first missed high →</a>
  </div><div class="pulse-comparison">
    <span>Compare the receiver at tick 458,661</span>
    <a href="#circuits?demo=growth&mode=scanmeter&word=01&t=458661">01 · first double low →</a>
    <a href="#circuits?demo=growth&mode=scanmeter&word=11&t=458661">11 · keeps running →</a>
  </div><div class="pulse-comparison">
    <span>One halt detector, two outcomes</span>
    <a href="#circuits?demo=growth&mode=bell&t=65">False alarm at 65 →</a>
    <a href="#circuits?demo=growth&mode=bell&t=1671969">A mark at 1,671,969 →</a>
  </div>`;
}

const demos={
  tags:["fourtag&t=208611","Follow a generated head"],
  simulation:["fold2&t=957","Explore two full rows"],
  counters:["joint&x=3&y=0&t=10","Step through two zero tests","counters"],
  memory:["shuttle&t=1459","Follow a stored result"],
  words:["stopcell&t=485","See a stop signal"],
  arithmetic:["balance","Test an equation"]
};

function missing(needs,id){
  return `<div class="proof-gaps"><h3>${id==="tags"?"Next goal · a fixed local halt signal":"Open steps for this approach"}</h3>
    <ul>${needs.map(([label,text])=>`<li><strong>${label}</strong> · ${text}</li>`).join("")}</ul>
  </div>`;
}

function section(route,index){
  const {id,name,summary,needs,groups,notes}=route;
  const demo=demos[id];
  return `<section class="card proof-route${index===0?" headline":""}" data-route="${id}" aria-labelledby="title-${id}">
    <div class="proof-heading">
      <h2 id="title-${id}" tabindex="-1">${needs?`<span>${rank(index)}</span>`:""}${name}</h2>
      ${demo?`<a class="source" href="#circuits?demo=${demo[2]??"growth"}${demo[0]?"&mode="+demo[0]:""}">${demo[1]} →</a>`:""}
    </div>
    <div class="route-overview">
      <p>${summary}</p>
      ${id==="tags"?comparison():""}
      ${id==="counters"?'<div class="pulse-comparison"><span>Physical arithmetic</span><a href="#simulator?computer=universal&study=transfer">Compare two transfer attempts →</a></div>':""}
      ${id==="memory"?'<div class="pulse-comparison"><span>Two-bit register</span><a href="#simulator?computer=bobbin&study=feedback">See a generated bit return →</a></div>':""}
      ${id==="simulation"?`<div class="pulse-comparison">
        <span>Trace a Rule 110 update in Rule 30</span>
        <a href="#circuits?category=simulation">Browse simulations →</a>
        <a href="#circuits?demo=growth&mode=twice110&word=00101%2FX&t=57">Flip the first result →</a>
      </div>`:""}
      ${needs?missing(needs,id):""}
      ${examplesFor(id)}
    </div>
    <h3 class="verified" id="results-${id}">Lean results <span>${size(route)}</span></h3>
    <div class="proof-results" role="region" aria-labelledby="title-${id} results-${id}" tabindex="0">
      ${groups.map(topic).join("")}
    </div>
    ${notes.length?`<details class="proof-notes">
      <summary>Research notes and references</summary>
      <div>${notes.join("")}</div>
    </details>`:""}
    <a class="proof-top" href="#proof">Back to approaches ↑</a>
  </section>`;
}

function jump({id,name,short,needs,gap},i){
  return `<li><a href="${routeLink(id)}" data-jump="${id}" aria-label="${name}">
    <span class="proof-rank">${needs?rank(i):"–"}</span>
    <span>${short}<small>${gap}</small></span>
  </a></li>`;
}

export function roadmap(){
  const strip=d=>`<span class="proof-strip" aria-hidden="true">${[...d.bits].map((bit,i)=>`<i class="${i<d.block?"read":"skip"} bit-${bit}"></i>`).join("")}</span>`;
  return `<div class="proof-intro">
    <div class="proof-lead"><span class="eyebrow">Universality · Theorem and proof</span>
      <h1>Universality in Rule 30</h1>
      <p>We prove that Rule 30 is universal for a precise halting test. Encode a program and its input in a finite row, then let Rule 30 run. A fixed external test of the newest row succeeds exactly on programs that halt. It can start arbitrarily late.</p>
      <div class="actions"><a class="solid" href="./rule30-proof.pdf">Read the proof · 6 pages</a>
        <a class="outline" href="./rule30-computer.pdf">Full whitepaper</a>
        <a class="plain" href="${home}/blob/${currentRevision}/Rule30/TrackPairReadSnapshotTheorem.lean#L69">Lean proof →</a>
      </div>
    </div>
    <a class="card proof-reading" href="#simulator?computer=eight&study=current-row">
      <span class="eyebrow">One test · two starting queues</span>
      <span class="strip-caption">Input 1 <b>Halt certified</b></span>
      ${strip(photograph(0,1))}
      <span class="strip-caption">Input 0 <b>No match at this width</b></span>
      ${strip(photograph(0,0))}
      <span class="strip-hint">The reader tests the first 41 cells shown here. It skips the 20 cells at the right edge. These counts are for one small example.</span>
      <span class="source">Run this test →</span>
    </a>
    <div class="proof-scope">
      <div><h2>What the reader does</h2><p>From the width <i>W</i> between the outermost 1s, the reader derives a possible history and checks what the eight rules would append. At a matching width, a block of zeros near the right edge ties that history to the actual input.</p></div>
      <div><h2>What the bound counts</h2><p>No clock or earlier row is needed. A test reads at most ⌊log₂ log₂ <i>W</i>⌋ adjacent cells. Finding the ends and calculating the test are external work. A failed test leaves the answer open.</p></div>
      <div><h2>What remains open</h2><p>A fixed local signal that works for every universal input without a width calculation. Halting reachability is RE-complete for this test. A hit may take arbitrarily long.</p></div>
    </div>
    ${signals()}
  </div>
  <div class="progress">
    <aside class="proof-index" aria-label="Approaches to universality">
      <h2>Approaches</h2>
      <ol>${approaches.map(jump).join("")}</ol>
      <div class="proof-search">
        <label for="find-results">Search Lean results</label>
        <input type="search" id="find-results" placeholder="Title, topic or theorem" aria-controls="proof-sections">
        <p id="proof-matches" role="status">${total} results across all groups</p>
      </div>
      <details class="proof-standard"><summary>What would a local proof require?</summary>
        <p>Choose a known universal source. Encode its program and input in a finite patch between fixed periodic backgrounds. Let Rule 30 run alone.</p>
        <p>Prove in Lean that each simulated step finishes, preserves all required data and can use unbounded memory. A fixed local signal must occur if and only if the source halts, with no deadline.</p>
        <p>The stationary target checks fixed sites at every tick. A second target follows a simple path determined by time alone. Both require the same local test for every input. A reader that stores the queue or steers by its contents supplies additional computation.</p>
      </details>
    </aside>
    <div id="proof-sections">
      <p hidden id="no-results">No matching Lean results. <button type="button">Clear search</button></p>
      ${approaches.map(section).join("")}
      <p class="minor">Proof sources · <a href="${home}/commit/${currentRevision}">Universality</a> · <a href="${home}/commit/${proofRevision}">General results</a> · <a href="${home}/commit/${counterRevision}">Two counters</a> · Run <code>make check</code> to verify.</p>
    </div>
  </div>`;
}

// Keep the details a reader opened when they jump between approaches or
// clear a search. Filtering temporarily reveals only matching topics.
export function showProofs(root,params){
  mountSignals(root);
  const example=attachExamples(root);
  const field=root.querySelector("#find-results");
  const panel=root.querySelector("#proof-sections");
  const status=root.querySelector("#proof-matches");
  const empty=root.querySelector("#no-results");
  const list=[...panel.querySelectorAll(".proof-route")].map(card=>{
    const link=root.querySelector('[data-jump="'+card.dataset.route+'"]');
    const topics=[...card.querySelectorAll(".proof-topic")].map(topic=>{
      const title=topic.querySelector("summary span").textContent;
      const entries=[...topic.querySelectorAll(".proof-item")].map(item=>({
        item, text:[card.querySelector("h2").textContent,card.dataset.route==="simulation"?"Rule 110":"",title,item.dataset.module,item.dataset.theorem,item.textContent].join(" ").toLowerCase()
      }));
      return {topic,entries,count:topic.querySelector(".proof-count")};
    });
    const results=card.querySelector(".proof-results");
    // Reveal the beginning of an expanded result without scrolling the page.
    results.onclick=event=>{
      const detail=event.target.closest("summary")?.parentElement;
      if(!detail)return;
      requestAnimationFrame(()=>{
        if(!detail.open||card.hidden)return;
        const box=results.getBoundingClientRect(),row=detail.getBoundingClientRect();
        const top=row.top-box.top-results.clientTop;
        const needed=top+row.height-results.clientHeight;
        if(top<0)results.scrollTop+=top;
        else if(needed>0)results.scrollTop+=Math.min(top,needed);
      });
    };
    return {card,link,topics,results};
  });
  function highlight(){
    const line=window.innerHeight*.25;
    const visible=list.filter(({card})=>!card.hidden);
    const atEnd=window.scrollY>0&&window.scrollY+window.innerHeight>=document.documentElement.scrollHeight-1;
    const active=atEnd?visible.at(-1):visible.findLast(({card})=>card.getBoundingClientRect().top<=line)??visible[0];
    for(const row of list){
      if(active===row)row.link.setAttribute("aria-current","location");
      else row.link.removeAttribute("aria-current");
    }
  }
  let saved;
  function search(){
    const query=field.value.toLowerCase().trim();
    const words=query.split(/\s+/);
    if(query&&!saved)saved={
      open:new Set(panel.querySelectorAll(".proof-topic[open]")),
      scroll:new Map(list.map(({results})=>[results,results.scrollTop]))
    };
    let matches=0;
    panel.classList.toggle("filtering",Boolean(query));
    for(const {card,topics,link,results} of list){
      let found=0;
      for(const {topic,entries,count} of topics){
        let n=0;
        for(const {item,text} of entries){
          item.hidden=!words.every(w=>text.includes(w));
          if(!item.hidden)n++;
        }
        count.textContent=n;
        found+=n;
        topic.hidden=!n;
        if(query)topic.open=n>0;
        else if(saved)topic.open=saved.open.has(topic);
      }
      card.hidden=!found;
      if(saved)results.scrollTop=query?0:saved.scroll.get(results);
      // Leave the index in place while typing. Every link can exit a search.
      link.classList.toggle("unmatched",!found);
      card.querySelector(".verified span").textContent=found;
      matches+=found;
    }
    empty.hidden=matches>0;
    if(!query)saved=null;
    status.textContent=query?`${matches} of ${total} results`:`${total} results across all groups`;
    if(panel.getBoundingClientRect().top<0&&field.getBoundingClientRect().top>0){
      panel.scrollIntoView({block:"start"});
    }
    highlight();
  }

  function jump(query){
    const show=example(query.get("lab"));
    if(show){
      if(field.value){field.value="";search();}
      show();
      highlight();
      return;
    }
    const target=list.find(({card})=>card.dataset.route===query.get("route"));
    if(!target){
      field.value="";
      search();
      window.scrollTo(0,0);
    }else{
      if(field.value){
        field.value="";
        search();
      }
      target.card.scrollIntoView({block:"start"});
      target.card.querySelector("h2").focus({preventScroll:true});
    }
    highlight();
  }
  field.oninput=search;
  empty.querySelector("button").onclick=()=>{
    field.value="";
    search();
    field.focus();
  };
  // Clicking a link already in the address bar does not fire hashchange.
  for(const {link} of list)link.onclick=()=>{
    if(link.hash===location.hash)jump(new URLSearchParams(link.hash.split("?")[1]));
  };
  for(const top of panel.querySelectorAll(".proof-top"))top.onclick=()=>{
    if(location.hash==="#proof")jump(new URLSearchParams());
  };
  window.addEventListener("scroll",highlight,{passive:true});
  jump(params);
  return {jump,dispose(){window.removeEventListener("scroll",highlight);}};
}
