import * as five from "./five-feedback.mjs";
import * as eight from "./snapshot.mjs";
import * as counters from "./counter-feedback.mjs";

const studies={
  bobbin:["feedback","Trace a returned write",five],
  eight:["current-row","Try the current-row reader",eight],
  universal:["transfer","See a physical transfer",counters]
};

// These are separate runs. Keep the selected program, queue and timeline
// intact when moving between the main trace and the experiment.
export function withStudy(root,key,params,player){
  const item=studies[key];
  if(!item)return player;
  const [slug,label,demo]=item;
  const card=root.querySelector(".bb > .card");
  card.insertAdjacentHTML("afterend",demo.markup());
  const panel=card.nextElementSibling;
  panel.tabIndex=-1;
  const jump=document.createElement("button");
  jump.type="button";
  jump.className="plain study-link";
  jump.textContent=label+" ↓";
  root.querySelector(".pc-info .actions").prepend(jump);
  function focus(){
    panel.focus({preventScroll:true});
    panel.scrollIntoView({block:"start"});
  }
  jump.addEventListener("click",focus);
  const dispose=demo.mount(root);
  const frame=params.get("study")===slug?requestAnimationFrame(focus):null;
  return {dispose(){
    if(frame!==null)cancelAnimationFrame(frame);
    jump.removeEventListener("click",focus);
    dispose?.();
    player.dispose();
  }};
}
