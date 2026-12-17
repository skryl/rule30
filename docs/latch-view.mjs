import {listen,clockGaps} from "./track-engine.mjs";

export function latchPanel(){
  return `<section id="bb-latch" hidden aria-label="Timing-only listener">
    <div class="bb-head"><h2>Listen to the gaps</h2><b id="listen-report"></b></div>
    <p>The browser schedules a pulse for each queue operation. The listener sees only the elapsed ticks between them. Try the same five-letter input with a late start.</p>
    <div class="bb-options">
      <button type="button" data-latch="00000">00000 · terminal cycle</button>
      <button type="button" data-latch="00100">00100 · live loop</button>
      <button type="button" data-latch="11101">11101 · false trigger test</button>
    </div>
    <div class="listen-bar">
      <span id="listen-start"></span>
      <select id="listen-mode" aria-label="Pulse timing"><option value="read">Read gaps</option><option value="launch">Launch gaps</option></select>
    </div>
    <div id="listen-strip" aria-label="Elapsed times modulo seven"></div>
    <p id="listen-note"></p>
    <p>Green digits are accepted remainders. Three accepted gaps ten positions apart complete a report. The outlined digits show the first such triple. Move the command above to restart the listener.</p>
    <details><summary>How can a listener start late?</summary>
      <p>In the compiled latch, a halt brings the queue back to <code>10000000</code> in phase zero every 40 commands. The timing listener remembers only the last 20 flags and the current gap modulo 7. Starting anywhere in that terminal cycle, it needs at most 61 pulses, including the first one. Silence over 61 pulses on a general input proves nothing about a later halt.</p>
      <p>This small example uses payload <code>010</code>. The browser reconstructs the exact pulse schedule using the sampled heads. The displayed 17-tick tile grid above is a separate encoding. Its regular reads carry no such timing information. Generating a reliable signal at a fixed site without this schedule is still open.</p>
      <div class="bb-links"><a class="source" href="https://github.com/skryl/rule30/blob/main/research/double_relay_bobbin_track/latch/README.md">Timing theorem →</a>
        <a class="source" href="#proof?lab=alarm">Compare physical alarms →</a></div>
    </details>
  </section>`;
}

export function showLatch($,f,k){
  const gaps=clockGaps(f,k,60,$("#listen-mode").value==="read"),flags=listen(gaps);
  const n=flags.findIndex(g=>g.hit);
  $("#listen-start").textContent="Pulses "+k+" – "+(k+gaps.length);
  $("#listen-report").textContent=n<0?"No report in view":"Report at pulse "+(k+n+1);
  $("#listen-strip").innerHTML=flags.map(({residue,flag},i)=>{
    const part=n>=0&&[n-20,n-10,n].includes(i);
    return `<span class="${flag?"accepted":""} ${part?"triple":""}" title="Gap ${k+i} · ${residue} modulo 7">${residue}</span>`;
  }).join("");
  $("#listen-note").textContent=n<0?
    (gaps.length<60?"The preview ends here. Move to an earlier command to see 60 gaps.":"No qualifying triple in these 60 gaps."):
    "Gaps "+(k+n-20)+", "+(k+n-10)+" and "+(k+n)+" qualify. The last gap closes on pulse "+(k+n+1)+".";
}
