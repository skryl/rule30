import {sendPanel,displaySend} from "./send-panel.mjs";
import {scanPanel,displayScan,stripPanel,displayStrip,wavePanel,displayWave} from "./rule110.mjs";
import {tagPanel,fourPanel,displayTag,displayFour} from "./four-station.mjs";
import {fieldPanel,displayField} from "./field.mjs";
import {meterPanel,displayMeter} from "./meter.mjs";
import {recallPanel,displayRecall} from "./recall85.mjs";
import {votePanel,displayVote} from "./vote.mjs";
import {cadencePanel,displayCadence} from "./cadence.mjs";
import {repetitionPanel,displayRepetition} from "./repetition.mjs";
import {pairfeedPanel,displayPairfeed} from "./pairfeed.mjs";
import {forgePanel,displayForge} from "./forge.mjs";
import {tripwirePanel,displayTripwire} from "./tripwire.mjs";
import {wheelPanel,displayWheel} from "./wheel.mjs";
import {hollyPanel,displayHolly} from "./holly.mjs";
import {loopbackPanel,displayLoopback} from "./loopback.mjs";
import {reelPanel,displayReel} from "./reel.mjs";
// Gate schedules hold sample times. Only show an operand or result once
// playback has passed the cell that supplies it.
import {readerPanel,displayReader} from "./halt-reader.mjs";
import {columnPanel,displayColumn} from "./halt-panels.mjs";
import {replyPanel,displayReplies} from "./halt-islands.mjs";
export const rounds=new Set(["drain","repeater","flaglink","miss2","dyad","bitqueue","nandpair","ring110","pulse110","bell110","strip110","scan110","fold110","atlas110","twice110","fold2","qbinary","qfour","qtrigger","qfree","qchord","qport","qflag","qreturn","reel","loopback","triplet","fourtag","station4","taglink","poll","rivet","scanmeter","thirteen","meter","recall85","plane","vote","cadence","exchange","repetition","pairfeed","forge","tripwire","wheel","holly","qduo","qneedle","qpocket","qstop","qmatch","qislands","qspruce","qreader","qalias","qpanel","qcut","qgrove","qduet","qmast","qrunway","qendless","qcanopy","qrestore","qfork","racorn","bwell","bchain2","rpair","qgrow","qlane","qretry","qseed","qspan","qfront","rdrum","rlive","btwist","btorch","qecho","qdock","qbeat","qgap","bocto","bquint","rrail","qsync","qcompare","qsplit","qpace","qdirect","qchild","qswap","qsum","qthree","bglimpse","bselect","bpair","qpriority","qcommon","qcopy","bdot","bedge","bcollide","bcut","qcanal","qnor","qrearm","bgrow","sparse","qtwin","brelay","qswitch","batch","shutter","qcycle","qfirst","qsieve","bstation","aperture","stopcell","siren","bell","qcontact","tagqueue","tagmark","walk","slots","reclaim","threegate","equity","sweepread","tritloop","balances","deck","gray","writeback","twowrites","routed","glider","seam","duplex",
  "fourkey","carryscan","walltest","shuttle","rayread","ribbon","mxprogram","mxloop","mxalarm",
  "vault","speednand","sampler","cues","journey","lasting"]);
function schedule(s){
  if(s.schedule)return s.schedule;
  const {events}=s;
  switch(s.mode){
    case "vault":case "speednand":{
      const saved=s.repeat.vault;
      const steps=s.repeat.steps.map(({t,after,h,arg,result},i)=>{
        const test=events[i*(saved?3:2)+1],edited=s.flip&&s.edit[0]===test.tick;
        const sample=saved?"AND "+test.value+(edited?" → 0":""):"Blocks "+test.value;
        return {t,after,result,tag:"NAND "+(i+1),
          reads:[[t,`${saved?"H":"Bit"} ${h} · command ${arg}`],[test.tick,sample]]};
      });
      return [saved?"Storage beyond the pair":"Countdown to NAND",steps,
        saved?"Compare the two live bits at each boundary with H, stored five sites past the 42-cell code.":
        "A final count of at least two blocks produces zero. An exhausted countdown produces one."];
    }
    case "sampler":{
      const steps=Array.from({length:8},(_,i)=>{
        const t=30+54*i,after=t+54;
        const v=s.cell(t,7),w=s.cell(t+19,10),answer=s.cell(t+24,7);
        return {t,after,tag:"NOR "+(i+1),result:s.cell(after,7),
          reads:[[t,"State "+v],[t+19,"Sample "+w],[t+22,"NOR "+answer],
            ...(!i&&s.flip?[[t+25,"Flip → "+(1-answer)]]:[]),
            [events[5+5*i].tick,"Pulse +"+(events[5+5*i].tick-t)]]};
      });
      return ["NOR every 54 ticks",steps,"Select a round to see the stored answer when it becomes the state of the next round."];
    }
    case "cues":{
      const steps=events.slice(1,-1).map(({tick:t,value},i)=>{
        const next=events[i+2],b=1-s.cell(t,10);
        return {t,after:next.tick,result:next.value,tag:"Gate "+(i+1),
          reads:[[t,`NAND(${value}, ${b})`],[next.tick,`Gap ${next.tick-t} ticks`]]};
      });
      return ["Time between cues",steps,"Select a gate to inspect its result. The next cue arrives as soon as the current NAND finishes."];
    }
    case "journey":{
      const steps=s.word.split("/").map((op,i)=>{
        const [start,marker,gate,read,command,ret]=events.slice(i*5,i*5+6);
        return {t:start.tick,after:ret.tick,result:ret.value,tag:`Trip ${i+1} · ${op}`,
          reads:[[start.tick,"Site 149 · "+start.value],[marker.tick,"Marker "+marker.value],
            [read.tick,`Site ${read.site} · ${read.value}`],[command.tick,"Gate "+command.value]]};
      });
      return ["Back to site 149",steps,"The distance and instruction are fixed at launch. Each tile shows the value on return."];
    }
    case "lasting":{
      const steps=events.slice(1).map((e,i)=>({t:events[i].tick,after:e.tick,result:e.value,tag:String(i),
        reads:[[e.tick,e.label+" · site "+e.site]]}));
      return ["Twelve consecutive samples",steps,"+ means a copy of the input, − means its opposite and = means either input gives the same bit."];
    }
  }
}

const cache=new WeakMap();
export function roundPanel(s){
  if(s.forge)return forgePanel(s);
  if(s.tripwire)return tripwirePanel(s);
  if(s.wheel)return wheelPanel(s);
  if(s.send)return sendPanel(s);
  if(s.holly)return hollyPanel(s);
  if(s.fourStation)return fourPanel(s);
  if(s.tagStation)return tagPanel(s);
  if(s.ruleWave)return wavePanel(s);
  if(s.ruleStrip)return stripPanel(s);
  if(s.ruleScan)return scanPanel(s);
  if(s.field)return fieldPanel(s);
  if(s.meter)return meterPanel(s);
  if(s.recall85)return recallPanel(s);
  if(s.vote)return votePanel(s);
  if(s.cadence)return cadencePanel(s);
  if(s.repetition)return repetitionPanel(s);
  if(s.pairfeed)return pairfeedPanel(s);
  if(s.loopback)return loopbackPanel(s);
  if(s.reel)return reelPanel(s);
  if(s.readerAt)return readerPanel();
  const [title,steps,hint]=schedule(s);
  cache.set(s,steps);
  return (s.signal?.frames&&s.signal?.trials?replyPanel():"")+(s.signal?.column?columnPanel(s):"")+`<div class="row spread"><h3>${title}</h3><span class="scan-status round-clock"></span></div>
    <div class="duet-line round-list">${steps.slice(0,12).map(()=>'<button data-pass><span></span><b>·</b><small></small></button>').join("")}</div>
    <div class="duet-status"><div class="duet-rule round-detail" aria-live="off"></div></div>
    <small>${hint}</small>`;
}

export function updateRound(panel,s,t){
  if(s.forge)return displayForge(panel,s,t);
  if(s.tripwire)return displayTripwire(panel,s,t);
  if(s.wheel)return displayWheel(panel,s,t);
  if(s.send)return displaySend(panel,s,t);
  if(s.holly)return displayHolly(panel,s,t);
  if(s.fourStation)return displayFour(panel,s,t);
  if(s.tagStation)return displayTag(panel,s,t);
  if(s.ruleWave)return displayWave(panel,s,t);
  if(s.ruleStrip)return displayStrip(panel,s,t);
  if(s.ruleScan)return displayScan(panel,s,t);
  if(s.field)return displayField(panel,s,t);
  if(s.meter)return displayMeter(panel,s,t);
  if(s.recall85)return displayRecall(panel,s,t);
  if(s.vote)return displayVote(panel,s,t);
  if(s.cadence)return displayCadence(panel,s,t);
  if(s.repetition)return displayRepetition(panel,s,t);
  if(s.pairfeed)return displayPairfeed(panel,s,t);
  if(s.loopback)return displayLoopback(panel,s,t);
  if(s.reel)return displayReel(panel,s,t);
  if(s.readerAt)return displayReader(panel,s,t);
  if(s.signal?.frames&&s.signal?.trials)displayReplies(panel,s,t);
  if(s.signal?.column)displayColumn(panel,s,t);
  const steps=cache.get(s),idx=s.index(t);
  const next=steps.findIndex(e=>e.after>=t),i=next<0?steps.length-1:next;
  const key=i+"/"+idx+(s.flip&&t>s.edit[0]?"+":"");
  if(panel.firstElementChild.dataset.round===key)return;
  panel.firstElementChild.dataset.round=key;
  const step=steps[i],base=Math.max(0,i-11);
  panel.querySelector(".round-clock").textContent=(s.signs?"Sample ":s.schedule?"Step ":"Round ")+(i+1)+" / "+steps.length;
  panel.querySelectorAll(".round-list button").forEach((b,j)=>{
    const {tag,after,result,t:start}=steps[j+base],seen=t>=after;
    b.dataset.pass=String(after);
    b.title="Jump to tick "+after;
    b.setAttribute("aria-pressed",String(j+base===i));
    b.classList.toggle("read",seen);
    const sign=s.signs?.[j+base];
    b.querySelector("span").textContent=tag;
    b.querySelector("b").textContent=seen?result:"·";
    b.querySelector("small").textContent=s.signs?
      (!seen?"·":sign==="Copy"?"+":sign==="Complement"?"−":"="):
      s.mode==="cues"?(seen?"+"+(after-start):"·"):"t "+after;
  });
  const parts=step.reads.filter(([tick])=>tick<=t).map(([,text])=>text);
  if(t>=step.after&&!s.signs)parts.push((s.schedule?"Result ":"Stored ")+step.result);
  panel.querySelector(".round-detail").textContent=parts.join("    /    ")||"Waiting for the first sample";
}
