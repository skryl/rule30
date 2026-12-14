// Verify the actual downloadable HTML with the browser's network disabled.
const {chromium}=require("playwright");
const {execFileSync}=require("node:child_process");
const {tmpdir}=require("node:os");
const {join}=require("node:path");
const fs=require("node:fs");
const assert=require("node:assert/strict");

(async()=>{
  const folder=fs.mkdtempSync(join(tmpdir(),"rule30-offline-"));
  const html=join(folder,"rule30-lab.html");
  const browser=await chromium.launch({executablePath:process.env.CHROMIUM_PATH||
    (fs.existsSync("/usr/bin/chromium")?"/usr/bin/chromium":undefined)});
  try {
    execFileSync("python3",["-c",
      'import sys,zipfile;zipfile.ZipFile("docs/rule30-lab.zip").extract("rule30-lab.html",sys.argv[1])',folder]);
    const source=fs.readFileSync(html,"utf8");
    const errors=[];
    for(const slow of [false,true]) {
      const page=await browser.newPage({offline:true,reducedMotion:"reduce"});
      page.setDefaultTimeout(10000);
      if(slow)await page.evaluate(()=>{window.WebAssembly=undefined;});
      page.on("pageerror",err=>errors.push(err.message));
      page.on("request",r=>{if(r.url().startsWith("http"))errors.push(r.url());});
      const at=(q,val)=>page.waitForFunction(([sel,v])=>document.querySelector(sel)?.textContent===v,[q,val]);
      await page.setContent(source);
      const go=async(hash,sel,val)=>{
        await page.evaluate(fragment=>{location.hash=fragment;},hash);
        await at(sel,val);
      };
      await go("circuits","h1","Circuits");
      assert.equal(await page.locator(".circuit-tabs a").count(),17);
      await page.locator('.circuit-tabs a[href$="demo=programs"]').click();
      await page.waitForSelector("#c-mode");
      await page.selectOption("#c-mode","digits");
      await page.waitForFunction(()=>document.querySelector("#c-mode")?.value==="digits");
      await go("circuits?demo=growth&mode=eqcounter&t=4983","#c-value","1");
      await go("circuits?demo=growth&mode=fourpass&t=1566","#c-value","111111");
      await go("circuits?demo=growth&mode=rhythm&flip=1&t=808","#c-value","01");
      await go("circuits?demo=growth&mode=counted&t=684","#c-value","2");
      await go("circuits?demo=growth&mode=counted&flip=1&t=684","#c-value","1");
      await go("circuits?demo=growth&mode=borrow&t=1728","#c-live h3 b","100111");
      await go("circuits?demo=growth&mode=compass&t=2690","#c-value","100");
      await go("circuits?demo=growth&mode=marked&t=117","#c-value","1");
      await go("circuits?demo=growth&mode=unary&t=28","#c-live h3 b","3");
      await go("circuits?demo=growth&mode=watch&word=7A55B613D8377713B264C993264C993264C99&t=580","#c-live .row span","First match at tick 580");
      await go("circuits?demo=growth&mode=watch&word=3D2ADB09EC1BBB89D93264C993264C993264C99&t=604","#c-live .row span","Silence proved at tick 604");
      await go("circuits?demo=growth&mode=handoff&t=205","#c-value","0");
      await go("circuits?demo=growth&mode=remote&t=3299","#c-value","1");
      await go("circuits?demo=growth&mode=remote&flip=1&t=3299","#c-value","0");
      await go("circuits?demo=growth&mode=pace&flip=1&t=28","#c-value","1");
      await go("circuits?demo=growth&mode=dyadic&t=1292","#c-value","100");
      await go("circuits?demo=growth&mode=shuttle&t=1459","#c-value","1");
      await go("circuits?demo=growth&mode=fourkey&t=512","#c-value","0010");
      await go("circuits?demo=growth&mode=carryscan&t=16","#c-value","0");
      await go("circuits?demo=growth&mode=walltest&t=6","#c-value","1001010");
      await go("circuits?demo=growth&mode=rayread&t=60083","#c-action","First report");
      await go("circuits?demo=growth&mode=ribbon&t=808","#c-value","01");
      await go("circuits?demo=growth&mode=mxprogram&t=101","#c-value","00001");
      await go("circuits?demo=growth&mode=mxloop&flip=1&t=84","#c-value","11");
      await go("circuits?demo=growth&mode=mxalarm&t=3233","#c-value","00001");
      await go("circuits?demo=growth&mode=cascade&flip=1&t=78072","#c-value","1");
      await go("circuits?demo=growth&mode=vault&t=1496","#c-value","010");
      await go("circuits?demo=growth&mode=sampler&t=108","#c-value","1");
      await go("circuits?demo=growth&mode=dfa&t=18390","#c-value","1");
      await go("circuits?demo=growth&mode=duetwatch&flip=1&t=16721","#c-value","01");
      await go("circuits?demo=growth&mode=gatepair&t=11489","#c-value","1");
      await go("circuits?demo=growth&mode=gatepair&flip=1&t=11489","#c-value","0");
      await go("circuits?demo=growth&mode=contact&t=17968","#c-value","0");
      await go("circuits?demo=growth&mode=renew&t=2089","#c-value","11");
      await go("circuits?demo=growth&mode=threegate&word=101/256&t=1330","#c-value","0");
      await go("circuits?demo=growth&mode=threegate&word=101/16384&state=1&t=104076","#c-value","1");
      await go("circuits?demo=growth&mode=equity&t=3912","#c-value","1");
      await go("circuits?demo=growth&mode=equity&flip=1&t=3912","#c-value","0");
      await go("circuits?demo=growth&mode=sweepread&word=5/6&t=33312","#c-value","1");
      await go("circuits?demo=growth&mode=tritloop&word=0/2&t=12512","#c-value","1");
      await go("circuits?demo=growth&mode=renew&state=1&t=2089","#c-value","00");
      await go("circuits?demo=growth&mode=balances&t=3584","#c-value","00");
      await go("circuits?demo=growth&mode=balances&state=3&flip=1&t=3584","#c-value","11");
      await go("circuits?demo=growth&mode=gray&t=224","#c-value","1");
      await go("circuits?demo=growth&mode=listen&t=256","#c-value","10101100");
      await go("circuits?demo=growth&mode=deck&t=832","#c-value","1");
      await go("circuits?demo=growth&mode=writeback&t=351","#c-value","10");
      await go("circuits?demo=growth&mode=writeback&state=1&flip=1&t=22","#c-value","0");
      await go("circuits?demo=growth&mode=compose&t=140","#c-live button:last-child b","1");
      await go("circuits?demo=growth&mode=compose&flip=1&t=100","#c-value","00");
      await go("circuits?demo=growth&mode=outputs&t=268","#c-value","1");
      await go("circuits?demo=growth&mode=travelpair&t=3807","#c-value","10");
      await go("circuits?demo=growth&mode=frontnor&t=3893","#c-value","10");
      await go("circuits?demo=growth&mode=reload&t=2900","#c-value","01");
      await go("circuits?demo=growth&mode=tasks&t=6001","#c-value","01");
      await go("circuits?demo=growth&mode=recall&flip=1&t=700","#c-action","Silent forever");
      await go("circuits?demo=growth&mode=mini&t=140","#c-value","0");
      await go("circuits?demo=growth&mode=quick&flip=1&t=136","#c-value","1010");
      await go("circuits?demo=growth&mode=watch&t=240","#c-live .row span","First match at tick 240");
      await go("circuits?demo=growth&mode=watch&flip=1&t=140","#c-live .row span","Silent forever from tick 140");
      await go("circuits?demo=growth&mode=sensor&t=5228","#c-live .row span","1 report");
      await go("circuits?demo=growth&mode=fresh&t=281","#c-value","0101");
      await go("circuits?demo=growth&mode=grow&t=41","#c-value","10");
      await go("circuits?demo=growth&mode=twowrites&t=64","#c-value","1111");
      await go("circuits?demo=growth&mode=routed&t=4096","#c-value","0");
      await go("circuits?demo=growth&mode=glider&t=396","#c-value","1");
      await go("circuits?demo=growth&mode=seam&t=970","#c-value","1");
      await go("circuits?demo=growth&mode=duplex&t=930","#c-value","11010101000");
      await go("circuits?demo=growth&mode=append&t=7958","#c-value","0");
      await go("circuits?demo=growth&mode=retain&flip=1&t=512","#c-value","000");
      await go("circuits?demo=growth&mode=capture&flip=1&t=19266","#c-value","0");
      await go("circuits?demo=storage&mode=store&flip=1&t=8198","#c-value","10");
      await go("circuits?demo=storage&mode=banks&t=8192","#c-value","1111");
      await go("circuits?demo=storage&mode=banks&flip=1&t=8192","#c-value","0100");
      await go("circuits?demo=storage&mode=tape&t=56","#c-value","01");
      await go("circuits?demo=storage&mode=alarm&t=885","#c-value","1");
      await go("circuits?demo=storage&mode=dot&t=53146","#c-value","1");
      await go("circuits?demo=storage&mode=seven&t=6720","#c-value","1");
      await go("circuits?demo=storage&mode=actions&t=271666","#c-value","1101");
      await go("simulator?t=316","#letters","RULE 30");
      await go("circuits?demo=programs&mode=paired&t=4096","#c-value","01");
      await go("circuits?demo=programs&mode=digits&t=3072","#c-value","3");
      await go("circuits?demo=programs&mode=branch&word=X&t=6180","#c-value","1");
      await go("circuits?demo=clocks&mode=zero&word=%2B%2B&t=3108","#c-value","1");
      if(!slow){
        await go("circuits?demo=programs&mode=product&word=%2B--&t=294564","#c-value","0");
        await go("circuits?demo=programs&mode=lookup&state=7&t=551890","#c-value","1");
      }
      await at('nav a[href="#proof"]',"Universality");
      await go("proof","h1","Is Rule 30 universal?");
      await page.close();
    }
    assert.deepEqual(errors,[]);
    console.log("Offline ZIP passed in Chromium with and without WebAssembly, with no network requests");
  } finally {
    await browser.close();
    fs.rmSync(folder,{recursive:true,force:true});
  }
})().catch(error=>{console.error(error);process.exitCode=1;});
