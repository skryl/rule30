// Follow every link, including the collapsed examples. Check the selected controls
// as well as the URL so that a fallback to default inputs fails the test.
const assert=require("node:assert/strict");

module.exports=async function catalog(page) {
  const search=page.locator("#lab-search");
  await search.fill("NAND");
  assert(await page.locator('[data-group="wake"] [data-run]:visible').count()>0);
  await search.fill("AND of four");
  assert.equal(await page.locator(".lab-group:visible").count(),1);
  assert(await page.locator(".lab-presets a:visible").count()>0);
  await search.fill("nonexistent");
  assert.equal(await page.locator(".lab-group:visible").count(),0);
  await search.fill("");
  assert.equal(await page.locator(".lab-group:visible").count(),8);
  assert.equal(await page.locator(".lab-group details[open]").count(),0);
  const links=await page.$$eval(".lab-group a",as=>as.map(a=>a.hash));
  assert.equal(new Set(links).size,links.length);
  const modes=demo=>new Set(links.map(h=>new URLSearchParams(h.split("?")[1]))
    .filter(p=>p.get("demo")===demo&&p.has("mode")).map(p=>p.get("mode")));
  for(const [demo,items] of Object.entries({programs:(await import("../docs/program-engine.mjs")).programs,
    clocks:(await import("../docs/clock-engine.mjs")).modes}))assert.deepEqual(modes(demo),new Set(Object.keys(items)));
  const errors=[];
  for(const [i,hash] of links.entries()){
    await page.evaluate(n=>{
      const a=document.querySelectorAll(".lab-group a")[n],d=a.closest("details");
      if(d)d.open=true;
      a.click();
    },i);
    await page.waitForSelector('.feedback-tabs [aria-current="page"]',{state:"attached"});
    const result=await page.evaluate(hash=>{
      const p=new URLSearchParams(hash.split("?")[1]),demo=p.get("demo")||"";
      const $=sel=>document.querySelector(sel),issues=[];
      function same(key,actual,expected=p.get(key)){
        if(expected!==null&&actual!==expected)issues.push([key,actual,expected]);
      }
      const check=(key,id)=>same(key,$("#"+id)?.value);
      const bits=sel=>same("bits",[...document.querySelectorAll(sel)].map(b=>b.textContent).join(""));
      const selected=id=>same("flip",$("#"+id)?.getAttribute("aria-pressed"),"true");
      same("lab",$(".feedback-tabs [aria-current]").hash,"#feedback"+(demo?"?demo="+demo:""));
      same("t",$("#tick")?.textContent);
      if(!demo){
        check("n","size");check("bits","initial");check("flip","copy");check("strip","strip");
      }else if(demo==="loop"){
        bits(".loop-inputs button b");check("right","loop-right");
        if(p.has("flip"))selected("loop-flip");
        if(p.has("rounds"))same("rounds",$("#loop-length").textContent.split(" ")[0]);
      }else if(demo==="moving"){
        check("mode","moving-mode");check("code","moving-code");
        bits(".moving-inputs:not([hidden]) button b");
        if(p.has("edit"))same("edit",$("#moving-edit").value,p.get("edit")[0]);
      }else if(demo==="packets"){
        check("machine","packet-machine");check("state","packet-start");
        same("ops",$("#packet-ops").value.replaceAll(" ",","));
      }else if(demo==="wake"){
        same("mode",$('[data-wake-mode][aria-pressed="true"]')?.dataset.wakeMode);
        same("gate",$('[data-wake-gate][aria-pressed="true"]')?.dataset.wakeGate);
        same("k",$('[data-wake-k][aria-current="step"]')?.dataset.wakeK);
        check("bits","wake-bits");
        if(p.has("flip"))selected("wake-flip");
      }else{
        const prefix=demo==="weighted"?"weighted-":"c-";
        for(const key of ["mode","state","word"])check(key,prefix+key);
        if(p.has("flip"))selected("c-flip");
      }
      return issues;
    },hash);
    if(result.length)errors.push({hash,result});
    await page.evaluate(()=>{location.hash="experiments";});
    await page.waitForSelector("#lab-search",{state:"attached"});
  }
  assert.deepEqual(errors,[]);
  console.log("Opened all "+(links.length-8)+" feedback examples and 8 group links");
};
