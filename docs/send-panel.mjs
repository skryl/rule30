// Reuse the transport and the grid. Switching an input keeps the same tick.
const dash="—";
const when=t=>t==null?dash:t.toLocaleString("en-US");
const timeList=xs=>xs.length?xs.map(when).join(" · "):dash;
const choose=(s,word,label=word)=>`<button data-loop-input="${word}" data-loop-at="0" aria-pressed="${s.word===word}">${label}</button>`;
const pick=(s,name,options)=>`<div class="row"><span>${name}</span>${options.map(x=>typeof x==="string"?choose(s,x):choose(s,...x)).join("")}</div>`;
const jumps=options=>`<div class="row"><span>Jump to</span>${options.map(([t,label])=>`<button data-pass="${t}">${label}</button>`).join("")}</div>`;
const card=(title,names)=>`<div class="reel-record">${[title,...names].map((name,i)=>
  `<div>${i?`<span>${name}</span>`:`<h3>${name}</h3>`}<b data-send-value></b></div>`).join("")}</div>`;

function instruments(s){
  const {turns,gate,slots}=s.send;
  switch(s.mode){
    case "bitqueue":
    case "nandpair":{
      const pins=[...s.word].map((bit,i)=>[s.word.slice(0,i)+(1-bit)+s.word.slice(i+1),"abcd"[i]+" · "+bit]);
      return [gate?"NAND feedback":"Four cyclic tag records",
        pick(s,"Flip pin",pins)+pick(s,"Load",["0000","0001","0010","0011","0110","1111"]),
        turns.map(({tick},k)=>[tick,k?"R"+k:"Read"]),
        card("Fixed taps",["a b c d","X / Y records","Extra tap · ¬a"])+
          card(gate?"Chain":"Five pops",gate?["Inputs p q","r = NAND(p,q)","s = NAND(q,r)"]:["Reads so far","Last head","Returned tail"]),
        gate?"Load 00pq. At R1 the last bit is r. At R2 the last two bits are r and s. Later turns also XOR with the old head.":
          "One bit selects one record. X is 01000 and Y is 00100. The first four returns complement the records in order. The next four restore them."];
    }
    case "dyad":
      return ["Two records · one detector",pick(s,"Input",["00","01","10","11"])+
        pick(s,"Cut a high",[["00/A","A on 00"],["00/B","B on 00"],["01/A","A on 01"],["10/B","B on 10"]]),
        s.events.map(e=>[e.tick,e.role==="Match"?"Hit "+e.id:e.id+" pops"]),
        card("Moving taps",["Pair","First new bit","Second new bit"])+card("Fixed window",["First bit high","Second bit high","All matches"]),
        "Only the 15-bit pattern 101000100011111 at sites 749–763 counts. The first channel reports before tick 1,330. A later report belongs to the second. All four ordinary programs keep running."];
    case "flaglink":
      return ["A moving flag reaches the port",pick(s,"Input",["1","0"])+pick(s,"Cut one cell",
        [["1/X","Copy 1"],["1/Y","Copy 2"],["1/Z","Copy 3"],["1/W","Copy 4"],["1/A","Arrival"],["1/P","Selector"]]),
        [[170,"Write"],[2878,"Child"],[20130,"Arrival"],[20134,"Port"],[20141,"Gate"],[21491,"Listen"]],
        card("Flag",["Generated","Daughter","Port · 9 to 12"])+card("Site −878",["Last 13 ticks","Row match","Column match"]),
        "At the port, 0110 occupies four adjacent sites. The alarm compares the last 13 readings with 0111101010000. Cut a copy cell, the arrival or the selector to test the connection."];
    case "miss2":
    case "drain":{
      const drain=s.mode==="drain";
      return [drain?"A packet after exhaustion":"Two misses at the port",
        drain?pick(s,"Input",["010","011"])+pick(s,"Cut one cell",
          [["010/W","Writer"],["010/P","Pending"],["010/R","Readback"],["010/E","Empty test"]]):
          pick(s,"Patch",["1","0","EARLY",["1/X","Cut probe"]]),
        s.events.filter(e=>e.role==="Catch"||e.id==="00"||e.id==="E"||!e.tick).map(e=>[e.tick,e.label]),
        card(drain?"Source guide":"Port",drain?["Tape","Packet dates","Catch"]:["Probe at 98","Data dates","Catch"])+
          card("Site 2",["Last 11 ticks","First 00 ends","First 0011 row"]),
        drain?"The moving reader explains the tape. The fixed alarm listens only for 00. Input 011 establishes a protective pattern at tick 9, before the other run empties.":
          "At phase 9 of each 11-tick round, low data at site 19 can meet an open gate at site 18. The catch and the clock break are different events."];
    }
    case "repeater":{
      const choices=[["D","Five zeros"],["E","Empty"],["X","Live loop"]].map(([code,label])=>[code+"/"+gate,label]);
      return ["Send on every empty return",pick(s,"Start",choices)+
        pick(s,"Listen",["101","110","100","111"].map(g=>[s.send.input+"/"+g,g]).concat([["E/101/X","Erase first"]])),
        slots.flatMap(({tick,t},k)=>[[tick,"Send "+k],[t+486,"Beat "+k]]),
        card("Sender",["Sites 4 to 7","Receiver","Site −869"])+card("Alarm",["Last 13 ticks","Row matches","Column ends"]),
        "1 means open, 0 means closed. Compare D/101 and X/101. A low counts as a lost beat only at an open receiver. This view covers three slots. The repeating schedule continues in the proof."];
    }
  }
}

export function sendPanel(s){
  const [title,controls,stops,cards,hint]=instruments(s);
  return `<div class="choice-chart loopback-chart send-chart">
    <div class="row spread"><h3>${title}</h3><span data-send-time></span></div>
    ${controls}${jumps(stops)}
    <div class="reel-pair">${cards}</div>
    <small>${hint}</small></div>`;
}

function values(s,t){
  const d=s.send,{turns,gate,readings,slots,start,edit,caught}=d;
  const seen=tick=>tick!=null&&t>=tick;
  const bits=tick=>seen(tick)?s.events.find(e=>e.tick===tick)?.value??dash:dash;
  const column=n=>d.trace.slice(Math.max(0,t+1-n),t+1).padStart(n,"·");
  const fired=start>=0&&seen(start+d.word.length-1);
  switch(s.mode){
    case "bitqueue":
    case "nandpair":{
      const k=turns.findLastIndex(r=>r.tick<=t),r=turns[k],clear=s.word.startsWith("00");
      const read=[k<0?"Loading":"R"+k,r?.bits??dash,r?r.bits.replaceAll("0","X").replaceAll("1","Y"):dash,r?.extra??dash];
      return read.concat(gate?[clear?"00pq":"Feedback",clear?s.word.slice(2):dash,
        clear&&k>=1?turns[1].bits[3]:dash,clear&&k>=2?turns[2].bits[3]:dash]:
        [k<0?"Ready":5*k+" pops",k+1,k>0?turns[k-1].bits[0]:dash,k>0?r.bits[3]:dash]);
    }
    case "dyad":{
      const r=readings.findLast(r=>seen(r.t)),hits=d.hits.filter(seen);
      return [r.valid?when(r.t):"Edited",r.bits,...readings.slice(1,3).map(v=>seen(v.t)&&v.valid?v.bits[1]:dash),
        hits.length+" hits",hits.some(h=>h<1330)?"Yes":t>=1330?"No":dash,
        hits.some(h=>h>=1330)?"Yes":t>=8514?"No":dash,timeList(hits)];
    }
    case "flaglink":
      return [seen(20141)?"Gate "+parseInt([...bits(20141)].reverse().join(""),2):"In transit",
        bits(170),bits(2878),bits(20134),fired?"Detected":"Listening",column(13),
        start>=0&&seen(start)?when(start):dash,fired?when(start+12):dash];
    case "drain":
    case "miss2":{
      const drain=s.mode==="drain",live=s.word==="011",changed=edit&&t>edit[0];
      const tape=live?[[0,"011"],[3,"11"],[21,"10"],[153,"010"],[177,"10 ↻"]]:
        [[0,"010"],[3,"10"],[21,"00"],[33,"0"],[57,"Empty"]];
      return [changed?"Edited":drain?"External":"Phase "+t%11,drain?(changed?dash:tape.findLast(([v])=>seen(v))[1]):bits(98),
        timeList(d.attempts.filter(seen)),seen(caught)?when(caught):dash,
        fired?"Broken":"Listening",column(11),fired?when(start+1):dash,seen(d.spatial)?when(d.spatial):dash];
    }
    case "repeater":{
      const k=slots.findLastIndex(r=>seen(r.tick)),r=slots[k];
      return ["Slot "+k,r.packet,seen(r.t)?r.open?"Open":"Closed":dash,
        seen(r.t+486)?!r.open?"No test":r.beat==="0"?"Lost high":"High":dash,
        fired?"Received":"Listening",column(13),timeList(slots.filter(v=>v.hit&&seen(v.t)).map(v=>v.t)),
        timeList(slots.filter(v=>v.hit&&seen(v.done)).map(v=>v.done))];
    }
  }
}

export function displaySend(panel,s,t){
  const v=values(s,t);
  panel.querySelector("[data-send-time]").textContent=(s.send.edit?"Diagnostic · ":"Tick ")+when(t);
  panel.querySelectorAll("[data-send-value]").forEach((b,i)=>b.textContent=v[i]);
  for(const b of panel.querySelectorAll("[data-loop-input]"))b.dataset.loopAt=t;
  for(const b of panel.querySelectorAll("[data-pass]"))b.setAttribute("aria-pressed",String(+b.dataset.pass===t));
}
