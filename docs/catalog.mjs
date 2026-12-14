// Use the same group definitions for direct links and the simulator menus.
import {groups,newGroups} from "./clock-view.mjs";
import {storage} from "./storage-engine.mjs";
import {programs} from "./program-engine.mjs";
import {modes} from "./clock-engine.mjs";
import {storageTitles} from "./storage-notes.mjs";

const url=(d,key,value)=>"#circuits?demo="+d+(key?"&"+key+"="+value:"");
const modesOf=(d,options,keys=Object.keys(options),param="mode")=>
  keys.map(k=>[url(d,param,k),Array.isArray(options[k])?options[k][0]:options[k],storageTitles[k]?.[0]]);
const families=(d,sections)=>Object.entries(sections).map(([label,list])=>[label,modesOf(d,storage,list)]);

export function catalog(main,experiments){
  const sections=[
    ["Start here",[
      [url("queue","n",2),"Two-slot NAND queue"],[url("queue","n",3),"Three-slot NAND queue"],
      [url("queue","n",4),"Four-slot NAND queue"],[url("loop"),"One-bit loop"]]],
    ...families("growth",newGroups),
    ...families("storage",groups),
    ["Clock control",modesOf("clocks",modes)],
    ["Moving register",modesOf("moving",{counter:"Down counter",cnot:"Controlled flip",program:"Mixed program",three:"Three-bit gate",toffoli:"Toffoli"})],
    ["Packet machines",modesOf("packets",{cycle:"Three-state counter",trit:"Trit register",bit:"Bit register",nand:"NAND fold"},undefined,"machine")],
    ["Signed counter",modesOf("weighted",{counter:"Displacement",probes:"Two probes",packets:"Packet timing",square:"One probe",phase:"Phase NAND"})],
    ["Gate memory",modesOf("wake",{bank:"16 gates",nand:"NAND link",right:"Rightward link"})],
    ["Logic",Object.entries(experiments).map(([k,e])=>[url(k),e.title])],
    ["Programs",modesOf("programs",programs)],
  ];
  const count=sections.reduce((n,[,items])=>n+items.length,0);
  const directory=document.createElement("section");
  directory.className="card catalog";
  directory.id="circuit-index";
  directory.innerHTML=`<div class="row spread"><h2>All circuits</h2>
    <input type="search" placeholder="Filter ${count} examples" aria-label="Filter circuits"></div>
    <p hidden role="status">No matching examples. Try “gate” or “memory”.</p>
    <div class="circuit-index">${sections.map(([label,items])=>`<div>
    <h3>${label}</h3>${items.map(([href,title,info])=>
      `<a href="${href}"${info?' title="'+info+'"':""}>${title}</a>`).join("")}</div>`).join("")}</div>`;
  main.append(directory);
  const field=directory.querySelector("input");
  const search=()=>{
    const q=field.value.trim().toLowerCase();
    let any=false;
    for(const group of directory.querySelectorAll(".circuit-index>div")){
      const prefix=group.querySelector("h3").textContent;
      let matches=false;
      for(const a of group.querySelectorAll("a")){
        a.hidden=![prefix,a.textContent,a.title].join(" ").toLowerCase().includes(q);
        matches||=!a.hidden;
      }
      group.hidden=!matches;any||=matches;
    }
    directory.querySelector("p").hidden=any;
  };
  field.oninput=search;
  const jump=document.createElement("button");
  jump.className="index-jump";jump.textContent="All circuits ↓";
  jump.setAttribute("aria-controls",directory.id);
  jump.onclick=()=>{directory.scrollIntoView({block:"start"});field.focus({preventScroll:true});};
  return jump;
}
