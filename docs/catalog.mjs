// The same group names and routes drive both tabs. Each example is a
// regular link so it can be opened in a new tab, copied or bookmarked.
import {programs} from "./program-engine.mjs";
import {modes as clocks} from "./clock-engine.mjs";

export const programExamples=[
  ["paired","Linked gates","Use a previous write","&word=88&state=24&t=4096"],
  ["single","Majority","Two controls high","&word=E8&state=24&t=2048"],
  ["digits","Growing counter","Find digit 3","&word=8&t=3072"],
  ["chain","Four encounters","Compare 01 and 11","&word=01&t=157"],
  ["forward","Return path","Flip a written bit","&flip=1&t=624"],
  ["toffoli","Gate at exit","Wait three rounds","&word=E3&t=12288"],
  ["five","Five states","Change B to C","&word=B&t=1028"],
  ["tiles","Parallel gates","Locate NAND","&word=7&t=6"],
  ["branch","Branch loop","Write and reuse a flag","&word=XH"],
  ["choose","Two decisions","X = 1, Y = 0","&word=%2B.&t=74568"],
  ["product","Multiply","Check 1 × −1 = −1","&word=%2B--&t=294564"],
  ["add","Three-bit sum","Wrap 7 + 2 to 1","&word=%2B%2B&state=7&t=31524"],
  ["router","Routing","Try commands 010","&word=010&t=49"],
  ["selector","Computed address","Flip one physical site","&word=01&flip=1&t=286"],
  ["pulses","Two pulses","Both controls low","&word=11&t=36"],
  ["lookup","Four-bit parity","Tap 4,915, phase 10","&word=6996&state=7&t=551890"]
];

const more=(label,params,note="")=>({label,params,note});
const mode=(id,label,note="",params={})=>more(label,{mode:id,...params},note);
const programInfo={
  branch:"XH",choose:"X, Y",product:"XY = Z",add:"7 + 2",router:"010",selector:"01",
  pulses:"11",lookup:"Parity",paired:"88",single:"Majority",digits:"8 launches",
  chain:"4 reads",forward:"NAND",toffoli:"B3",five:"B",tiles:"16 gates"
};
const programInput={add:{state:7},lookup:{state:7},five:{state:0}};
const clockInfo={zero:"+−",square:"−.",countdown:"++",latch:"1452603",loop:"1 ↔ 0",four:"2 0C 1 3C",memory:"1 bit"};
const queue=(n,flip=0,t,strip=0)=>({n,bits:"1".repeat(n+1),flip,...(strip?{strip}:{}),...(t?{t}:{})});
const gateNames=["Hold","Flip","Clear","Set","Add if odd","Add if even","Subtract"];
export const feedbackGroups=[
  {id:"",title:"NAND queue",about:"Follow a result back to the head.",items:[
    more("Two-bit queue",{n:2},"6 steps"),more("Three-bit queue",{n:3},"9 steps"),
    more("Four-bit queue",{n:4},"XOR reader"),more("Flip the first write",queue(2,1,576)),
    more("Flip the returning read",queue(2,2,576)),more("Flip both",queue(2,3,576))
  ],extra:[
    more("Second strip",queue(4,0,230,1)),
    ...[2,3,4].flatMap(n=>[
      more(n+" bits · first failure",{n,bits:"0".repeat(n+1),t:[0,0,1344,2250,2990][n]}),
      ...(n===2?[]:["write","read","both"].map((label,i)=>more(n+" bits · flip "+label,queue(n,i+1,[0,0,192,225,230][n]*(n+1)))))
    ])
  ]},
  {id:"loop",title:"One-bit loop",about:"Trace one write through a full round.",items:[
    more("Conditional load",{bits:"001",t:6},"Select D"),more("Keep the register",{bits:"110",t:6},"Select R"),
    more("Write the inverse",{bits:"001",t:7}),more("Read it back",{bits:"001",t:8}),
    more("Flip one write",{bits:"001",flip:0,t:8}),more("Extend the run",{rounds:32},"32 rounds")
  ],extra:[more("Nonzero right tail",{bits:"101",right:"1011",t:12})]},
  {id:"moving",title:"Moving register",about:"Follow two or three bits as they travel.",items:[
    mode("counter","Down counter","2 bits"),mode("cnot","Controlled flip","2 bits"),
    mode("program","Mixed program","00101101",{code:"00101101"}),mode("three","Three-bit gate","Half-adder",{bits:"000"}),
    mode("toffoli","Toffoli","110",{bits:"110"}),mode("counter","Flip the XOR result","",{edit:"Z0",t:4})
  ],extra:[
    ...["X","Y"].map(c=>mode("counter","Flip "+c,"",{edit:c+"0",t:4})),
    ...["11","10","1","0","001","000","00","01"].map(code=>mode("program","Program "+code,"",{code,bits:"00"}))
  ]},
  {id:"packets",title:"Packet machines",about:"Read a command stream one packet at a time.",items:[
    more("NAND fold",{machine:"nand"}),more("Bit register",{machine:"bit"},"4 actions"),
    more("Three-state counter",{machine:"cycle"},"Modulo 3"),more("Trit register",{machine:"trit"},"27 maps"),
    more("Divisibility by three",{machine:"trit",state:0,ops:"swap01,swap12,swap12,swap01,swap12"},"10010")
  ],extra:Object.entries({nand:["0","1"],bit:["hold","flip","set","clear"],cycle:["inc","up","down"],
    trit:["swap01","swap12","merge"]}).flatMap(([machine,list])=>list.map(ops=>more(machine+" · "+ops,{machine,ops})))},
  {id:"weighted",title:"Signed counter",about:"See changes in timing become arithmetic.",items:[
    mode("counter","Displacement","++−",{word:"++-"}),mode("probes","Two probes","++−−",{word:"++--"}),
    mode("packets","Packet timing","BPNA",{word:"BPNA"}),mode("square","One probe","Site 14",{word:"++--"}),
    mode("phase","Phase NAND","NAB",{word:"NAB",state:1})
  ],extra:[
    ...["++-+","+-.", "--+"].map(word=>mode("counter","Count "+word,"",{word})),
    ...["++-+","--+-"].map(word=>mode("probes","Compare "+word,"",{word})),
    ...["++-","+-.", "--+"].map(word=>mode("square","Square "+word,"",{word})),
    ...["AAA","AAB","NAA","NAB"].map(word=>mode("phase","Phase "+word,"",{word,state:1,t:word[0]==="N"?660:672}))
  ]},
  {id:"wake",title:"Gate memory",about:"Read five stored bits and connect gates.",items:[
    mode("bank","All 16 gates","5 bits",{bits:"1101",k:2,t:1102}),
    mode("nand","NAND link","151 ticks",{bits:"1101",k:1}),mode("right","Rightward link","168 ticks",{bits:"1101",k:1}),
    mode("nand","Flip the NAND source","",{bits:"1101",k:1,flip:1,t:1097}),
    mode("right","Flip the rightward source","",{bits:"1101",k:1,flip:1,t:1115})
  ],extra:[
    mode("nand","Read NAND at tick 1,097","",{bits:"1101",k:1,t:1097}),
    mode("right","Read rightward at tick 1,115","",{bits:"1101",k:1,t:1115}),
    ...Array.from({length:16},(_,i)=>{
      const gate=i.toString(16).toUpperCase();
      return mode("bank","Gate "+gate,"",{bits:"1101",k:2,gate,t:1102});
    })]},
  {id:"clocks",title:"Clock control",about:"Let a count or a phase select the next action.",
    items:Object.entries(clocks).map(([id,[label]])=>mode(id,label,clockInfo[id])).concat([
      mode("zero","Positive count","++",{word:"++",t:3552}),mode("loop","Flip one clock cell","",{flip:1,t:3852}),
      mode("memory","Flip the stored bit","",{flip:1,t:2688})
    ]),
    extra:[
      mode("zero","Zero · 432 ticks","",{word:"+-",t:3540}),mode("loop","Two speeds · ordinary","",{t:3852}),
      mode("memory","Read and write · ordinary","",{t:2688}),
      ...[0,1].map(state=>mode("four","2C from phase "+state,"",{word:"2C",state,t:state?1740:1764})),
      ...gateNames.flatMap((name,i)=>[0,1].map(state=>mode("latch",name+" on "+state,"",{word:String(i),state})))
    ]},
  {id:"programs",title:"Programs",about:"Run a branch, experiment with a circuit or edit a truth table.",
    items:Object.entries(programs).map(([id,[label,word,,,state]])=>
      mode(id,label,programInfo[id],{word,...(state==null?{}:{state}),...programInput[id]})).concat([
      mode("forward","Flip a returned write","",{flip:1,t:624}),mode("selector","Flip the computed address","",{word:"01",flip:1,t:286}),
      mode("chain","Flip the first result","",{flip:1,t:157}),mode("toffoli","Gate at exit","E3",{word:"E3",t:12288})
    ]),
    extra:[
      ...programExamples.filter(([id])=>!["forward","selector","toffoli","branch"].includes(id))
        .map(([id,label,sub,query])=>mode(id,label+" · "+sub,"",Object.fromEntries(new URLSearchParams(query)))),
      mode("branch","Branch loop · first flag reused","",{word:"XH",t:12360}),mode("branch","Hold then flip","",{word:"HX"}),mode("choose","Choose the constant","",{word:"..",t:74568}),
      mode("product","Unequal product","",{word:"+-+",t:294564}),mode("paired","Count four phases","",{word:"FC"}),
      mode("chain","Three writes","",{word:"11"}),mode("five","Switch A","",{word:"A"}),
      mode("five","Switch C","",{word:"C"}),mode("single","Parity of three","",{word:"96"}),
      mode("single","AND of three","",{word:"80",state:28}),
      ...[["8000","AND"],["FFFE","OR"],["E880","At least three"]].map(([word,label])=>mode("lookup",label+" of four","",{word,state:15}))
    ]}
];

export const feedbackLabs=feedbackGroups.map(({id,title})=>[id,title]);
const href=(id,params={})=>{
  const q=new URLSearchParams(id?{demo:id,...params}:params).toString();
  return "#feedback"+(q?"?"+q.replaceAll("&","&amp;"):"");
};
const row=(id,{label,note,params})=>`<a data-run href="${href(id,params)}"><span>${label}</span>${note?`<small>${note}</small>`:""}</a>`;
export function directory() {
  const groups=feedbackGroups.map(({id,title,about,items,extra})=>`<article class="lab-group" data-group="${id}">
    <h3><a href="${href(id)}">${title}<svg aria-hidden="true" width="17" height="17" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-linecap="round" stroke-width="2"><path d="M5 12h14m-6-6 6 6-6 6"/></svg></a></h3>
    <p>${about}</p>
    <div class="lab-runs">${items.map(r=>row(id,r)).join("")}</div>
    <details><summary>More examples <span>${extra.length}</span></summary><div class="lab-presets">${extra.map(r=>row(id,r)).join("")}</div></details>
  </article>`);
  return `<section class="catalog" aria-labelledby="lab-header">
    <div class="lab-head"><h2 id="lab-header">Feedback examples</h2>
      <label><span>Find an example</span><input type="search" id="lab-search" placeholder="Try NAND or clock" autocomplete="off"></label></div>
    <p class="lab-status" role="status"></p>
    <div class="lab-groups">${groups.join("")}</div>
  </section>`;
}

export function bindDirectory(root) {
  const search=root.querySelector("#lab-search");
  const status=root.querySelector(".lab-status");
  const groups=Array.from(root.querySelectorAll("[data-group]"),group=>({
    group,details:group.querySelector("details"),title:group.querySelector("h3").textContent,
    rows:Array.from(group.querySelectorAll("[data-run]")),open:false
  }));
  let filtering=false;
  const normalize=text=>text.toLowerCase().replaceAll("−","-").replaceAll("‑","-");
  search.oninput=()=>{
    const query=normalize(search.value.trim());
    let count=0;
    for(const g of groups){
      if(!filtering)g.open=g.details.open;
      let matches=0,extra=0;
      for(const link of g.rows) {
        const key=normalize(g.title+" "+Array.from(link.children,c=>c.textContent).join(" "));
        link.hidden=!!query&&!key.includes(query);
        if(!link.hidden){matches++;if(g.details.contains(link))extra++;}
      }
      g.group.hidden=!matches;
      g.details.hidden=!extra;
      g.details.open=query?!!extra:g.open;
      g.details.querySelector("summary span").textContent=extra;
      count+=matches;
    }
    filtering=!!query;
    status.textContent=!query?"":count?(count+" matching "+(count===1?"example":"examples")):"No matches. Try a gate, a register or a program name.";
  };
}
