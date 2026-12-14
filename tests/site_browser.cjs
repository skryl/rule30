// Node + Playwright, using a temporary HTTP server under the same project path as Pages.
// Optionally pass the actual GitHub Pages URL to check the published site.
const {chromium}=require("playwright");
const assert=require("node:assert/strict");
const http=require("node:http");
const fs=require("node:fs");
const path=require("node:path");

function serve() {
  const root=path.resolve(__dirname,"../docs");
  const mime={".json":"application/json",".html":"text/html",".mjs":"text/javascript",".css":"text/css",".woff2":"font/woff2",".svg":"image/svg+xml"};
  return http.createServer((req,res)=>{
    const name=new URL(req.url,"http://localhost").pathname;
    const file=path.resolve(root,name.slice(8)||"index.html");
    if(!name.startsWith("/rule30/")||!file.startsWith(root+"/")||!fs.existsSync(file)||!fs.statSync(file).isFile()) {
      res.writeHead(404).end();return;
    }
    res.writeHead(200,{"Content-Type":mime[path.extname(file)]??"text/plain"});
    fs.createReadStream(file).pipe(res);
  });
}
async function run() {
  const remote=process.argv[2], server=remote?null:serve();
  if(server)await new Promise(resolve=>server.listen(0,"127.0.0.1",resolve));
  const base=remote??"http://127.0.0.1:"+server.address().port+"/rule30/";
  const errors=[];
  const browser=await chromium.launch({executablePath:process.env.CHROMIUM_PATH||(fs.existsSync("/usr/bin/chromium")?"/usr/bin/chromium":undefined)});
  try {
    const page=await browser.newPage({viewport:{width:1366,height:850},reducedMotion:"reduce",permissions:["clipboard-write","clipboard-read"]});
    page.setDefaultTimeout(5000);
    page.on("pageerror",err=>errors.push(err.message));
    page.on("console",msg=>{if(msg.type()==="error")errors.push(msg.text())});
    const at=async (sel,value)=>page.waitForFunction(([sel,value])=>document.querySelector(sel)?.textContent===value,[sel,value]);
    const time=t=>at("#tick",String(t));
    const click=sel=>page.locator(sel).first().click();
    const action=name=>click('[data-action="'+name+'"]');
    const setTick=async n=>{
      await page.locator("#scrub").evaluate((el,t)=>{el.value=t;el.dispatchEvent(new Event("input"))},n);
      await time(n);
    };
    await page.goto(base,{waitUntil:"networkidle"});
    await time(0);
    await page.waitForTimeout(170);
    await time(0);
    await action("next");await time(1);
    await action("next");await time(4);
    await action("prev");await time(1);
    await action("back");await time(0);
    await page.locator("#space").focus();
    await page.keyboard.press("ArrowRight");
    assert(await page.locator(".inspect").isVisible());
    await page.keyboard.press("Escape");
    await page.locator("#content").focus();
    await page.keyboard.press("ArrowRight");await time(1);
    await page.keyboard.press("Shift+ArrowRight");await time(4);
    await page.keyboard.press("Space");await page.waitForTimeout(285);await page.keyboard.press("Space");
    assert(Number(await page.textContent("#tick"))>4);
    await action("restart");await time(0);
    await setTick(137);await at("#letters","RUL····");
    await click("#share");
    const link=await page.evaluate(()=>navigator.clipboard.readText());
    assert(link.startsWith(base+"#simulator?code=69693CA0"));
    await setTick(316);await at("#letters","RULE 30");
    await at("#ab","A0B0");
    await click("#format");await at("#letters","52554C45203330");
    assert.equal(await page.locator("#log tr").count(),56);
    await page.goto(link);await time(137);await at("#letters","RUL····");
    await click("#guide");await page.keyboard.press("Escape");
    await click("#edit");await page.fill("#hex","invalid");await click("#editor button[type=submit]");
    assert((await page.textContent("#editor .error")).length>0);
    await page.fill("#hex","66 66");await click("#editor [data-bit='0']");await click("#editor [data-bit='1']");
    await click("#editor button[type=submit]");await at("#end","4");
    for(const [i,ab] of ["00","10","01","11","00"].entries()){
      await time(i);await at("#ab","A"+ab[0]+"B"+ab[1]);
      if(i!==4)await action("next");
    }
    await page.selectOption("#preset","0");await at("#end","316");
    await click('[data-pc="8"]');await time(27);
    await click(".ascii");await time(27);
    await click(".frame");await action("plus");await action("minus");
    await click('nav a[href="#instructions"]');
    await page.waitForSelector(".truth");
    assert.equal(await page.locator(".opcodes a").count(),16);
    for(let i=0;i<16;i++){
      const op=i.toString(16).toUpperCase();
      await click('.opcodes a[href*="op='+op+'&"]');await at(".hex-code",op);
      for(let j=0;j<4;j++){
        await page.locator(".truth a").nth(j).click();
        const a=j&1,b=j>>1;
        await at("#decoded","AB = "+a+b);
        await action("next");
        const first=[3,12].includes(i)?a:[6,9].includes(i)?1-a:0;
        await at("#decoded","A′B′ = "+first+((i>>j)&1));
      }
    }
    await click('nav a[href="#experiments"]');
    for (const [name,value] of Object.entries({nand:"1",unary:"0",carrier:"0",toffoli:"011",wire:"Blank",counter:"1 / 7",copies:"0110 · 0110"})) {
      await click('.experiment-links [href$="='+name+'"]');
      await page.waitForSelector('.experiment-links a[aria-current][href$="='+name+'"]');
      await setTick(Number(await page.textContent("#end")));
      if(name==="counter") assert((await page.textContent("#read-value")).endsWith("/ 7"));
      else await at("#read-value",value);
    }
    await click('nav a[href="#feedback"]');
    await page.waitForSelector("#observed");
    await at("#read-raw","Direct read · 111");
    await action("next");await time(192);await at("#read-raw","Direct read · 110");
    await click('.jump[data-sample="2"]');await time(384);await at("#read-raw","Direct read · 100");
    await page.selectOption("#copy","1");await at("#read-raw","Direct read · 110");await time(384);
    await action("next");await at("#read-raw","Direct read · 100");
    await page.selectOption("#copy","3");await at("#read-raw","Direct read · 001");await time(576);
    await click("#share");
    const copied=await page.evaluate(()=>navigator.clipboard.readText());
    assert(copied.endsWith("#feedback?n=2&bits=111&flip=3&strip=0&t=576"));
    await click("#limit");await time(1344);await at("#queue-match","≠ Expected 0 | 11");
    await page.selectOption("#size","3");await at("#end","2250");
    await click("#limit");await time(2250);await at("#queue-match","≠ Expected 0 | 111");
    await page.selectOption("#size","4");await at("#end","2990");await at("#read-raw","11111 ⊕ 00000 = 11111");
    await page.selectOption("#strip","1");await at("#read-sites","6074 · 6097 · 6120 · 6143 · 6166");
    await page.selectOption("#initial","01010");await at("#read-raw","01010 ⊕ 00000 = 01010");
    assert.equal(await page.locator("#copy option").count(),1);
    await click("#limit");await time(2990);await at("#queue-match","≠ Expected 0 | 1111");
    await page.goto(copied);await time(576);await at("#read-raw","Direct read · 001");
    await page.goto(base+"#feedback?n=4&bits=invalid&flip=40");await at("#read-raw","11111 ⊕ 00000 = 11111");
    await click('.feedback-tabs a[href*="demo=loop"]');
    await at("#end","30");await setTick(6);await at("#loop-phase","Select");await at("#loop-value","1");
    await click("#loop-c");await at("#loop-value","0");
    await click("#loop-r");await at("#loop-value","1");
    await page.selectOption("#loop-right","1011");await time(6);await at("#loop-value","1");
    await click("#loop-flip");await time(8);await at("#loop-value","0");
    await click("#loop-extend");await at("#end","54");await time(8);
    await setTick(54);await at("#loop-value","0");
    await click("#loop-flip");await at("#loop-value","1");
    await click('nav a[href="#proof"]');await page.waitForSelector(".done");assert.equal(await page.locator(".done").count(),9);
    const routes=["simulator?t=316","instructions?op=B&t=3","experiments?demo=nand&t=8","experiments?demo=copies&t=215","feedback?n=4&flip=3&t=230&strip=1","feedback?demo=loop&flip=1&t=10","proof"];
    for (const width of [320,390,680,768,1024,1440]) {
      await page.setViewportSize({width,height:820});
      for(const hash of routes) {
        await page.goto(base+"#"+hash);
        await page.waitForFunction(slug=>document.querySelector("nav [aria-current]").hash==="#"+slug,hash.split("?")[0]);
        await page.evaluate(()=>document.fonts.ready);
        await page.evaluate(()=>new Promise(resolve=>requestAnimationFrame(()=>requestAnimationFrame(resolve))));
        const spill=await page.evaluate(()=>[...document.querySelectorAll("body,nav,.topbar .wrap,.samples,.sampled,.sites,.monitor,.bar,.workspace,.controls,.opcodes,.bench,.card,.plot-tools,.now-panel,.out-panel,.lesson,.actions")].filter(el=>el.scrollWidth>el.clientWidth+1).map(el=>[el.className,el.scrollWidth-el.clientWidth]));
        assert.deepEqual(spill,[],width+" "+hash+" horizontal overflow "+JSON.stringify(spill));
      }
    }
    await page.emulateMedia({reducedMotion:"no-preference"});
    await page.goto(base+"#simulator");await page.waitForSelector("#tick");
    await page.waitForFunction(()=>Number(document.querySelector("#tick").textContent)>2);
    await page.selectOption("#speed","8");
    await time(316);
    await at("#letters","RULE 30");
    assert.deepEqual(errors,[]);
    console.log("Chromium passed all 64 gate cases, program playback, keyboard, editing, shared URL, experiments, feedback and six viewport widths at "+base);
  } finally {
    await browser.close();
    server?.close();
    if(errors.length)console.error(errors);
  }
}
run().catch(err=>{console.error(err);process.exit(1)});
