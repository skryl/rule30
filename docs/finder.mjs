// Shared controls for the two searchable benches. Toggling a list
// changes only the grid. The player, current tick and queries survive.
export const normalize=s=>s.toLowerCase().replace(/[^a-z0-9ε]+/g," ").trim();
export const words=s=>normalize(s).split(" ").filter(w=>!["a","an","the","at","to","of"].includes(w));
export const includes=(text,keys)=>keys.every(k=>text.includes(k)||k.length>3&&k.endsWith("s")&&text.includes(k.slice(0,-1)));
export const asText=txt=>String(txt).replaceAll("&","&amp;").replaceAll("<","&lt;").replaceAll(">","&gt;").replaceAll('"',"&quot;");

export function finder(kind,topics,picks){
  return `<div class="structure-search">
    <label><svg width="19" height="19" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" aria-hidden="true"><circle cx="10" cy="10" r="7"/><path d="M15 15l6 6"/></svg>
      <input type="search" id="${kind}-search" aria-label="Search ${kind}s" placeholder="Search by name or function…" autocomplete="off"></label>
    <span class="minor">Try</span>${picks.map(q=>`<button data-find="${q}">${q}</button>`).join("")}
  </div>
  <div class="finder-tools">
    <div class="structure-filter" role="group" aria-label="${kind==="circuit"?"Circuit categories":"What does it do?"}">
      <button data-topic="">All</button>
      ${Object.entries(topics).map(([id,name])=>`<button data-topic="${id}">${name}</button>`).join("")}
    </div>
    <button id="${kind}-toggle" class="finder-toggle" aria-controls="${kind}-list" aria-expanded="true">
      <svg width="17" height="17" viewBox="0 0 20 20" stroke="currentColor" stroke-width="1.5" fill="none" aria-hidden="true"><rect x="1.5" y="2.5" width="17" height="15" rx="2"/><path d="M7 3v14M14.5 7l-3 3 3 3"/></svg>
      <span>Hide list</span>
    </button>
  </div>`;
}

const collapsed=new Set();
export function bindList(main,kind){
  const list=main.querySelector("#"+kind+"-list");
  const toggle=main.querySelector("#"+kind+"-toggle");
  const set=closed=>{
    if(closed)collapsed.add(kind);else collapsed.delete(kind);
    list.hidden=closed;
    list.parentElement.classList.toggle("list-closed",closed);
    toggle.setAttribute("aria-expanded",String(!closed));
    toggle.querySelector("span").textContent=closed?"Show list":"Hide list";
  };
  set(collapsed.has(kind));
  toggle.onclick=()=>set(!list.hidden);
  const show=()=>{if(list.hidden)set(false);};
  main.querySelector("#"+kind+"-search").addEventListener("input",show);
  main.querySelectorAll("[data-topic],[data-find]").forEach(b=>b.addEventListener("click",show));
  return show;
}
