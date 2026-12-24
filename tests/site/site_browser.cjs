// Node + Playwright, using a temporary HTTP server under the same project path as Pages.
// Optionally pass the actual GitHub Pages URL to check the published site.
const {chromium}=require("playwright");
const assert=require("node:assert/strict");
const http=require("node:http");
const fs=require("node:fs");
const path=require("node:path");

function serve() {
  const root=path.resolve(__dirname,"../../docs");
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
    page.setDefaultTimeout(Number(process.env.SITE_TIMEOUT_MS)||(remote?15000:5000));
    if(remote)page.setDefaultNavigationTimeout(45000);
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
    await click('#inspect-op');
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
    await require("./site_computers.cjs")(page,base);
    await click('nav a[href="#structures"]');
    await at("#structure-name","Station");
    await at("#structure-bits","01");
    const checkList=async(kind,canvas,clock)=>{
      const toggle=page.locator("#"+kind+"-toggle"),list=page.locator("#"+kind+"-list");
      const position=()=>page.locator(".structure-search").evaluate(el=>{
        const rect=el.getBoundingClientRect();
        return [".finder-toggle","label","#share"].map(sel=>{
          const box=el.querySelector(sel).getBoundingClientRect();
          return [box.left-rect.left,box.top-rect.top,box.width,box.height];
        });
      });
      const initial=await position();
      assert.equal(await page.locator(".structure-search #share").getAttribute("aria-label"),"Share this run");
      const width=await page.locator(canvas).evaluate(el=>el.clientWidth);
      const before=await page.textContent(clock);
      assert.equal(await toggle.getAttribute("aria-controls"),kind+"-list");
      await toggle.click();
      assert.equal(await toggle.getAttribute("aria-expanded"),"false");
      assert.equal(await list.isVisible(),false);
      assert.deepEqual(await position(),initial);
      assert.equal(await toggle.getAttribute("aria-label"),"Show list");
      assert.ok(await page.locator(canvas).evaluate(el=>el.clientWidth)>width+140);
      assert.equal(await page.textContent(clock),before);
      await toggle.click();
      assert.equal(await toggle.getAttribute("aria-expanded"),"true");
      assert.equal(await list.isVisible(),true);
      assert.deepEqual(await position(),initial);
      assert.equal(await toggle.getAttribute("aria-label"),"Hide list");
      assert.equal(await page.textContent(clock),before);
    };
    await checkList("structure","#structure-grid","#structure-tick");
    await page.waitForFunction(()=>document.querySelector("#structure-grid").width===document.querySelector("#structure-grid").clientWidth*devicePixelRatio);
    assert.equal(await page.locator("#structure-minus").isDisabled(),true);
    const bounds=()=>page.locator("#structure-grid").getAttribute("aria-label");
    const original=await bounds();
    await click("#structure-plus");await at("#structure-fit","125%");
    assert.notEqual(await bounds(),original);
    await click("#structure-minus");await at("#structure-fit","100%");
    assert.equal(await bounds(),original);
    await click("#structure-plus");await click("#structure-plus");
    await click('[data-move="back"]');await at("#structure-tick","Tick 1296");
    await click("#structure-toggle");
    await click("#share");
    const zoomed=base+"#structures?term=station&t=1296&zoom=160";
    await page.waitForFunction(async link=>(await navigator.clipboard.readText())===link,zoomed);
    await click("#structure-toggle");
    await page.reload();await at("#structure-tick","Tick 1296");await at("#structure-fit","160%");
    assert.equal(page.url(),zoomed);
    await click("#structure-fit");await at("#structure-fit","100%");
    await click('[data-move="next"]');await at("#structure-bits","01");
    assert.equal(await bounds(),original);
    const colors=await page.locator("#structure-grid").evaluate(el=>{
      const data=el.getContext("2d").getImageData(0,0,el.width,el.height).data;
      const palette=new Set();
      for(let i=0;i<data.length;i+=4)palette.add((data[i]<<16)+(data[i+1]<<8)+data[i+2]);
      return [0xc5a3ff,0xffca68,0xbaff77].map(c=>palette.has(c));
    });
    assert.deepEqual(colors,[true,true,true]);
    await click("#structure-toggle");
    await click('[data-find="Relay"]');
    await at("#structure-bits","1101101101010000");
    await click('[data-move="start"]');await at("#structure-tick","Tick 1168");
    await click('[data-move="next"]');await at("#structure-tick","Tick 1169");
    await click("#structure-run");await time(1297);
    await page.goBack();await at("#structure-tick","Tick 1169");
    await page.fill("#structure-search","");await click('[data-topic="queue"]');
    await click('[data-term="reel"]');await at("#structure-name","Fixed-head queue");
    await page.fill("#structure-search","zzzzzz");await at("#structure-count","0 entries");
    await click("#structure-clear");await at("#structure-name","Station");
    await click('nav a[href="#circuits"]');
    await at("h1","Circuits");
    assert.deepEqual(await page.locator("nav a").allTextContents(),["Simulator","Circuits","Structures","Universality"]);
    assert.equal(await page.locator(".small-lab").count(),0);
    assert.equal(await page.locator(".structure-filter [data-topic]").count(),16);
    const coverage=await page.evaluate(()=>{
      const links=()=>[...document.querySelectorAll("#circuit-items a")].map(a=>a.hash);
      const all=links(),seen=new Set(),empty=[];
      for(const b of document.querySelectorAll("[data-topic]"))if(b.dataset.topic){
        b.click();
        const filtered=links();
        if(!filtered.length)empty.push(b.dataset.topic);
        for(const link of filtered)seen.add(link);
      }
      document.querySelector('[data-topic=""]').click();
      return {missing:all.filter(link=>!seen.has(link)),empty};
    });
    assert.deepEqual(coverage,{missing:[],empty:[]});
    await at("#circuit-count","342 circuits");
    assert.equal(await page.locator("#circuit-items a").count(),342);
    assert.equal(await page.locator(".catalog a[href*=growth]").count(),258);
    await action("next");await time(192);
    await checkList("circuit","#space","#tick");
    await click("#circuit-toggle");
    await click('[data-find="Rule 110"]');
    await at("#circuit-count","9 circuits");
    assert.ok(await page.locator("#circuit-list").isVisible());
    await time(192);
    await click('[data-topic="simulation"]');
    assert.deepEqual(await page.locator("#circuit-items a").evaluateAll(as=>as.map(a=>a.hash.split("mode=")[1])),["scan110","fold110","atlas110","twice110","fold2","strip110","ring110","pulse110","bell110"]);
    await click("#circuit-sort");
    await click('#circuit-items a[href$="mode=fold2"]');await page.waitForSelector("[data-rs-row]");
    await at("#circuit-count","9 circuits");
    assert.equal(await page.inputValue("#circuit-search"),"Rule 110");
    assert.equal(await page.inputValue("#c-mode"),"fold2");
    assert.equal(await page.locator('#circuit-items [aria-current][href$="mode=fold2"]').count(),1);
    await at("#circuit-sort","Sort by purpose");
    await setTick(957);await at("#c-rows span:nth-child(3) b","1111110111000001");
    await checkList("circuit","#space","#tick");
    await click("#circuit-toggle");
    await click("#share");
    await page.waitForFunction(async ()=>{
      const link=await navigator.clipboard.readText();
      return link.includes("demo=growth")&&link.includes("mode=fold2")&&link.includes("t=957");
    });
    await click("#circuit-toggle");
    await at('[data-rs-row="2"]',"1111110111000001");
    await click("#c-rows");await page.waitForSelector("[data-rs-in]:focus");
    await page.fill("#circuit-search","zzzzzz");await at("#circuit-count","0 circuits");
    await click("#circuit-clear");await at("#circuit-count","342 circuits");
    await page.setViewportSize({width:360,height:750});
    await click("#circuit-toggle");assert.equal(await page.locator("#circuit-list").isVisible(),false);
    await click('[data-find="NAND"]');
    assert.ok(await page.locator("#circuit-items").isVisible());
    await page.setViewportSize({width:1366,height:850});
    await page.fill("#circuit-search","reset");
    await page.waitForSelector(".extra-sources a[href*=QUAD_COMMAND_RECALL]:visible");
    await page.fill("#circuit-search","28-tick");
    assert.equal(await page.locator(".catalog a:visible").count(),1);
    await click(".catalog a:visible");await at("#end","252");
    await page.goto(base+"#circuits?demo=ping",{waitUntil:"networkidle"});
    await at("#ping-status","Run begins");
    await at("#tick","755,333");
    assert.equal(await page.locator(".ping-track:visible").count(),4);
    assert.equal((await page.locator(".ping-track:visible b").allTextContents()).join(""),"1100");
    await action("step");await at("#ping-status","No match");
    await action("next");await at("#tick","904,554");await at("#ping-status","Second mark missed");
    await click('[data-size="6"]');await at("#ping-status","Consecutive mark");
    assert.equal(await page.locator(".ping-track:visible").count(),6);
    await click("#share");
    assert.equal(await page.evaluate(()=>navigator.clipboard.readText()),base+"#circuits?demo=ping&word=1&size=6&t=904554");
    await action("prev");await at("#ping-status","Run begins");
    await page.fill("#ping-word","0");await click("#ping-input button");
    await at("#ping-status","No match");
    assert.equal(await page.locator("[data-at]").count(),0);
    await page.fill("#ping-word","101");await click("#ping-input button");
    await at("#ping-status","Run begins");
    await click('[data-at="1352217"]');await at("#tick","1,352,217");
    await action("restart");await at("#ping-status","Filling history");
    await action("next");await at("#ping-status","Run begins");
    await page.goto(base+"#feedback?demo=programs&mode=paired&word=88&state=24&t=4096");
    await time(4096);await at("#c-value","01");
    assert.equal(page.url(),base+"#circuits?demo=programs&mode=paired&word=88&state=24&t=4096");
    await page.goto(base+"#experiments?demo=copies&t=215");
    await time(215);await at("#read-value","0110 · 0110");
    assert.equal(page.url(),base+"#circuits?demo=copies&t=215");
    await page.goto(base+"#feedback?n=3&t=225");await time(225);
    assert.equal(await page.inputValue("#size"),"3");
    await page.goto(base+"#experiments");await time(0);
    assert.equal(page.url(),base+"#circuits");
    await page.setViewportSize({width:375,height:820});
    const openCircuit=async demo=>{
      await click('[data-topic=""]');
      const targets={queue:"queue&n=2",counters:"counters&mode=joint",moving:"moving&mode=counter",
        packets:"packets&machine=cycle",weighted:"weighted&mode=counter",clocks:"clocks&mode=zero",
        programs:"programs&mode=branch",storage:"storage&mode=store",growth:"growth&mode=grow"};
      const href="#circuits?demo="+(targets[demo]??demo);
      await click('#circuit-items a[href="'+href+'"]');
      await page.waitForFunction(h=>location.hash===h&&document.querySelector("#circuit-items [aria-current]")?.hash===h,href);
    };
    await openCircuit("toffoli");
    await page.waitForSelector("#read-value");
    await openCircuit("loop");
    await page.waitForSelector("#loop-mode");
    await page.setViewportSize({width:1366,height:850});
    for (const [name,value] of Object.entries({nand:"1",unary:"0",carrier:"0",toffoli:"011",wire:"Blank",counter:"1 / 7",copies:"0110 · 0110"})) {
      await openCircuit(name);
      await page.waitForSelector('#circuit-items a[aria-current][href$="='+name+'"]');
      await setTick(Number(await page.textContent("#end")));
      if(name==="counter") assert((await page.textContent("#read-value")).endsWith("/ 7"));
      else await at("#read-value",value);
    }
    await openCircuit("queue");
    await page.waitForSelector("#observed");
    await at("#read-raw","Direct read · 111");
    await action("next");await time(192);await at("#read-raw","Direct read · 110");
    await click('.jump[data-sample="2"]');await time(384);await at("#read-raw","Direct read · 100");
    await page.selectOption("#copy","1");await at("#read-raw","Direct read · 110");await time(384);
    await action("next");await at("#read-raw","Direct read · 100");
    await page.selectOption("#copy","3");await at("#read-raw","Direct read · 001");await time(576);
    await click("#share");
    const copied=await page.evaluate(()=>navigator.clipboard.readText());
    assert(copied.endsWith("#circuits?n=2&bits=111&flip=3&strip=0&t=576"));
    await click("#limit");await time(1344);await at("#queue-match","≠ Expected 0 | 11");
    await page.selectOption("#size","3");await at("#end","2250");
    await click("#limit");await time(2250);await at("#queue-match","≠ Expected 0 | 111");
    await page.selectOption("#size","4");await at("#end","2990");await at("#read-raw","11111 ⊕ 00000 = 11111");
    await page.selectOption("#strip","1");await at("#read-sites","6074 · 6097 · 6120 · 6143 · 6166");
    await page.selectOption("#initial","01010");await at("#read-raw","01010 ⊕ 00000 = 01010");
    assert.equal(await page.locator("#copy option").count(),1);
    await click("#limit");await time(2990);await at("#queue-match","≠ Expected 0 | 1111");
    await page.goto(copied);await time(576);await at("#read-raw","Direct read · 001");
    await page.goto(base+"#circuits?n=4&bits=invalid&flip=40");await at("#read-raw","11111 ⊕ 00000 = 11111");
    await openCircuit("loop");
    await at("#end","30");await setTick(6);await at("#loop-phase","Select");await at("#loop-value","1");
    await click("#loop-c");await at("#loop-value","0");
    await click("#loop-r");await at("#loop-value","1");
    await page.selectOption("#loop-right","1011");await time(6);await at("#loop-value","1");
    await click("#loop-flip");await time(8);await at("#loop-value","0");
    await click("#loop-extend");await at("#end","54");await time(8);
    await setTick(54);await at("#loop-value","0");
    await click("#loop-flip");await at("#loop-value","1");
    const shareFeedback=async fields=>{
      await click("#share");
      const url=await page.evaluate(()=>navigator.clipboard.readText());
      assert(url.startsWith(base+"#circuits?"));
      const params=new URLSearchParams(new URL(url).hash.split("?")[1]);
      for(const [key,value] of Object.entries(fields))assert.equal(params.get(key),value);
      return url;
    };
    await openCircuit("counters");
    await time(10);await action("step");await at("#count-status","Match now");
    await click('[data-count-edit=x]');await at("#count-status","Silent forever");
    await click('[data-count-edit=none]');await at("#count-status","Match now");
    await page.fill("#count-x","0");await page.fill("#count-y","4");
    await click("#count-input button");await time(0);
    await click('[data-count-edit=y]');await at("#count-status","Silent forever");
    await click('[data-count-edit=x]');await at("#count-status","Match now");
    await shareFeedback({demo:"counters",mode:"joint",x:"0",y:"4",edit:"xy",t:"11"});
    await page.selectOption("#count-mode","early");await time(6);
    await page.fill("#count-y","0");await click("#count-input button");await time(0);
    await click('[data-count-edit=x]');await time(7);await at("#count-status","Match now");
    await page.selectOption("#count-mode","return");await time(1);
    await click("[data-count-example]");await time(768);await at("#end","2121");
    await at('[data-count-record="768"] span:last-child',"1");
    await click('[data-count-edit=transfer]');await time(768);await at("#end","2121");
    await at('[data-count-record="768"] span:last-child',"3");
    await click('[data-count-record="784"]');await time(784);
    await shareFeedback({demo:"counters",mode:"return",x:"4",y:"1",edit:"transfer",t:"784"});
    await click('[data-count-edit=drain]');await time(1296);await at("#end","1353");
    await action("next");await time(1353);await at("#count-status","Match now");
    await click('[data-count-edit=none]');await time(1296);await at("#end","2121");
    await page.selectOption("#count-mode","beat");
    await page.fill("#count-x","0");await page.fill("#count-y","2");
    await click("#count-input button");await time(0);await setTick(512);
    await at("#count-status","Missing high");
    await at("#count-sample","Decoded from timing · X = 0, Y = 2");
    await click('[data-count-edit=pin]');await time(16);
    await setTick(512);await at("#count-status","Silent forever");
    await shareFeedback({demo:"counters",mode:"beat",x:"0",y:"2",edit:"pin",t:"512"});
    await click('[data-count-edit=none]');await time(16);
    await action("next");await time(17);
    await page.selectOption("#count-mode","fold");
    await page.fill("#count-x","3");await page.fill("#count-y","9");
    await click("#count-input button");await time(0);await at("#end","21049");
    await click('[data-count-edit=w1]');await time(713);
    await at("#count-sample","Site 10251 reads 0. Flipped to 1.");
    await action("next");await time(715);
    await setTick(21049);await at("#count-status","Silent forever");
    await shareFeedback({demo:"counters",mode:"fold",x:"3",y:"9",edit:"w1",t:"21049"});
    await click('[data-count-edit=none]');await time(713);
    await setTick(21049);await at("#count-status","Missing high");
    await page.selectOption("#count-mode","fixed");
    await page.fill("#count-x","3");await page.fill("#count-y","1");
    await click("#count-input button");await time(0);await at("#end","13899");
    await click('[data-count-t="12"]');await time(12);
    await at("#count-probe","Site 7083 · Digit 0");
    await at("#count-bits","111001");
    await click('[data-count-t="13"]');await time(13);
    await at("#count-probe","Site 7085 · Gate 1");
    await click('[data-count-t="742"]');await time(742);
    await at("#count-probe","Site 6570 · Key confirmed");
    await click('[data-count-t="559"]');await time(559);
    await at("#count-sample","Site 6689 reads 1. Incoming bit 1.");
    await click('[data-count-t="585"]');await time(585);
    await at("#count-sample","Site 6689 now reads 0 after 26 ticks.");
    await setTick(13899);await at("#count-status","Missing high");
    await click('[data-count-edit=w1]');await time(583);
    await action("next");await time(585);
    await at("#count-sample","Site 6689 now reads 1 after 26 ticks.");
    await setTick(13899);await at("#count-status","Silent forever");
    await shareFeedback({demo:"counters",mode:"fixed",x:"3",y:"1",edit:"w1",t:"13899"});
    await page.selectOption("#count-mode","nine");await time(39);
    assert.equal(await page.getAttribute("#count-x","max"),"2");
    await click('[data-nine="example"]');await time(39);await at("#count-status","X = 2 · Y = 0");
    await action("next");await time(598);await at("#count-window","1110");
    await action("next");await time(1157);await at("#count-status","X = 0 · Y = 2");
    await page.selectOption('[data-nine-line="2"]',"swap");await time(1716);
    await at("#count-status","X = 2 · Y = 0");
    await click('[data-nine="add"]');await time(3393);
    await click('[data-nine="remove"]');await time(2834);
    await shareFeedback({demo:"counters",mode:"nine",x:"2",y:"0",program:"move,move,swap,swap,inc.Y",t:"2834"});
    await page.fill("#count-x","1");await click("#count-input button");await time(0);
    await at("#count-window","1000");
    assert.equal(await page.inputValue('[data-nine-line="2"]'),"swap");
    await page.selectOption("#count-mode","joint");await time(10);
    assert.equal(await page.getAttribute("#count-x","max"),"65535");
    await openCircuit("moving");
    await at("#moving-xy","00");await at("#end","32");
    await click('[data-moving-point="1"]');await time(2);await at('[data-moving-point="1"] b',"0");
    await click('[data-moving-point="2"]');await time(4);await at("#moving-value","3");
    await page.selectOption("#moving-right","1011");await time(4);await at("#moving-xy","11");
    await click("#moving-x");await at("#moving-xy","00");
    await click("#moving-y");await at("#moving-xy","01");
    await click("#moving-x");await at("#moving-xy","10");
    await click("#moving-y");await at("#moving-xy","11");
    await click("#moving-extend");await time(4);await at("#end","64");
    await action("restart");
    for(const [edit,xy] of [["X","00"],["Y","10"],["Z","10"]]){
      await page.selectOption("#moving-edit",edit);await time(4);await at("#moving-xy",xy);
    }
    const diagnostic=await shareFeedback({demo:"moving",mode:"counter",edit:"Z0",right:"1011",rounds:"16",t:"4"});
    await page.selectOption("#moving-edit","");await time(4);await at("#moving-xy","11");
    await page.goto(diagnostic);await time(4);await at("#moving-xy","10");
    assert.equal(await page.inputValue("#moving-edit"),"Z");
    await page.selectOption("#moving-mode","cnot");await time(0);
    await action("next");await time(4);await at("#moving-xy","01");
    await action("next");await time(8);await at("#moving-xy","00");
    await page.selectOption("#moving-mode","program");
    await page.fill("#moving-code","10x");await click("#moving-editor button");
    assert((await page.textContent("#moving-error")).length>0);
    await page.fill("#moving-code","01 101");await click("#moving-editor button");await at("#end","20");
    await click('[data-moving-command="1"]');await time(4);await at("#moving-command","101110");
    await action("next");await time(8);await at("#moving-xy","11");
    const mixed=await shareFeedback({demo:"moving",mode:"program",bits:"00",code:"01101",t:"8"});
    assert.equal(await page.locator("[data-moving-code]").count(),8);
    for(const [code,xy] of [["11","00"],["1","01"],["001","00"],["00","01"],["10","10"],["0","11"],["000","10"],["01","11"]]){
      await click('[data-moving-code="'+code+'"]');await time(0);
      assert.equal(await page.locator("[data-moving-code].active").getAttribute("data-moving-code"),code);
      await setTick(4*code.length);await at("#moving-xy",xy);
    }
    await page.goto(mixed);await at("#end","20");await time(8);await at("#moving-xy","11");

    await openCircuit("packets");
    await at("#packet-state","0");await at("#end","864");
    await action("next");await time(144);await at("#packet-state","1");
    await setTick(287);await at("#packet-time","Tick 144");await at("#packet-state","1");
    await page.selectOption("#packet-start","2");await time(287);await at("#packet-state","0");
    await click('[data-read="3"]');await time(432);await at("#packet-state","2");
    await page.selectOption("#packet-machine","nand");await at("#end","576");
    await click('[data-read="2"]');await time(192);await at("#packet-state","0");
    await page.selectOption("#packet-machine","bit");await at("#end","780");
    await page.fill("#packet-ops","invalid");await click("#packet-editor [type=submit]");
    assert((await page.textContent("#packet-error")).length>0);
    await click("#packet-clear");
    for(const op of ["set","hold","flip"])await click('[data-append="'+op+'"]');
    assert.equal(await page.inputValue("#packet-ops"),"set hold flip");
    await click("#packet-editor [type=submit]");await at("#end","468");
    await click('[data-read="2"]');await time(312);await at("#packet-state","1");
    await action("next");await time(468);await at("#packet-state","0");
    const mapTrit=async outputs=>{
      for(const [i,j] of outputs.entries())await click('.packet-matrix [data-input="'+i+'"][data-output="'+j+'"]');
      await click("#packet-compile");
    };
    await mapTrit([0,1,2]);await at("#end","0");
    assert(await page.isDisabled(".play"));assert(await page.isDisabled("#scrub"));
    await page.selectOption("#packet-start","2");await at("#packet-state","2");
    await mapTrit([1,2,0]);await at("#end","432");await at("#packet-shortest","swap12 swap01");
    await click('[data-read="1"]');await time(216);await at("#packet-state","1");
    await at("#packet-site","Sites -110 to -95");await at("#packet-bits","0000100011100001");
    const packets=await shareFeedback({demo:"packets",machine:"trit",state:"2",ops:"swap12,swap01",t:"216"});
    await action("next");await time(432);await at("#packet-state","0");
    await click("#packet-count");await at("#end","864");
    await page.goto(packets);await time(216);await at("#packet-state","1");
    assert.equal(await page.inputValue("#packet-ops"),"swap12 swap01");
    await page.goto(base+"#circuits?demo=packets&machine=bit&ops=__proto__&state=45&t=156");
    await time(156);await at("#end","780");await at("#packet-state","1");
    assert.equal(await page.inputValue("#packet-start"),"0");
    await openCircuit("weighted");
    await at("#weighted-balance","0");await at("#end","1824");
    await at("#w-site","Read at site 944");
    await action("next");await time(216);await at("#w-trit","Trit 2");
    await action("next");await time(444);await at("#weighted-balance","+1");
    await click(".w-location button");await time(1824);await at("#weighted-verdict","+40 sites");
    await page.fill("#weighted-word","+x");await click("#weighted-editor button");
    assert((await page.textContent("#weighted-error")).length>0);
    await page.fill("#weighted-word","− . +");await click("#weighted-editor button");
    await action("restart");await action("next");await time(204);await at("#w-trit","Trit 0");
    await action("next");await time(420);await at("#weighted-balance","−1");
    await click('.w-letter[data-wtick="852"]');await at("#weighted-balance","−1");
    await click(".w-location button");await time(1368);await at("#weighted-verdict","0 sites");

    await click("#w-switch");await at("#end","3996");
    await click(".w-probe");await time(1332);await at("#w-bit-0","0");await at("#w-bit-1","·");
    await at("#weighted-verdict","Waiting");await at("#w-probe-word-0 em","0");
    const probes=await shareFeedback({demo:"weighted",mode:"probes",word:"-.+",state:"1",t:"1332"});
    assert(probes.includes("%2B"));
    await click(".w-probe:nth-child(2)");await time(3996);await at("#weighted-verdict","Balanced");
    for(const [word,index] of [["++-",0],["--+",1]]){
      await page.fill("#weighted-word",word);await click("#weighted-editor button");
      await click(".w-probe:nth-child(2)");await time(3996);
      await at("#w-bit-"+index,"1");await at("#w-probe-word-"+index+" em","1");
      await at("#weighted-verdict","Unequal");
    }
    await page.goto(probes);await time(1332);await at("#weighted-verdict","Waiting");
    assert.equal(await page.inputValue("#weighted-word"),"-.+");
    await page.selectOption("#weighted-mode","packets");
    assert.equal(await page.locator("[data-wop]").count(),15);
    for(const [op,input,tick,trit] of [["P",2,228,1],["N",1,204,0],["M",0,216,1]]){
      await click('[data-wop="'+op+'"][data-from="'+input+'"]');
      await action("restart");await action("next");await time(tick);await at("#w-trit","Trit "+trit);
      assert.equal(await page.inputValue("#weighted-state"),String(input));
    }
    await page.goto(base+"#circuits?demo=weighted&mode=packets&word=P&state=2&t=228");
    await time(228);await at("#weighted-verdict","+20 sites");await at("#w-trit","Trit 1");
    await page.selectOption("#weighted-state","0");await at("#weighted-verdict","0 sites");
    await page.goto(base+"#circuits?demo=weighted&word=++-&t=1368");
    await time(1368);await at("#weighted-verdict","+20 sites");
    assert.equal(await page.inputValue("#weighted-word"),"++-");

    await page.goto(base+"#circuits?demo=moving&mode=toffoli&bits=110&t=12");
    await time(12);await at("#moving-abd","111");await at("#moving-raw","1110111");
    await page.goto(base+"#circuits?demo=moving&mode=three&bits=000&t=12");
    await time(12);await at("#moving-abd","010");
    for(const [word,bit,answer] of [["%2B%2B--",0,"Balanced"],["%2B%2B%2B-",1,"Unequal"]]){
      await page.goto(base+"#circuits?demo=weighted&mode=square&word="+word+"&t=19200");
      await time(19200);await at("#w-bit-0",String(bit));await at("#weighted-verdict",answer);
    }
    await page.goto(base+"#circuits?demo=weighted&mode=phase&word=NAB&state=1&t=660");
    await time(660);await at("#w-parity","1");await at("#w-data","1");await at("#weighted-verdict","0");
    await shareFeedback({demo:"weighted",mode:"phase",word:"NAB",t:"660"});
    for(const [word,x,y,z,t] of [["AAA","0","0","1",672],["AAB","0","1","1",672],["NAA","1","0","1",660],["NAB","1","1","0",660]]){
      await click('[data-phase="'+word+'"]');await setTick(t-12);await at("#weighted-verdict","·");
      await action("next");await time(t);await at("#w-parity",x);await at("#w-data",y);await at("#weighted-verdict",z);
    }
    await page.goto(base+"#circuits?demo=wake&bits=1101&mode=bank&gate=7&k=2&t=1102");
    await time(1102);await at("#wake-visible","1");await at("#wake-history","00011");
    await at('[data-wake-gate="7"] b',"0");await click('[data-wake-gate="F"]');
    await at('[data-wake-gate="F"] b',"1");await click("#wake-all");await at("#wake-recovered","1101");
    await click('[data-wake-mode="right"]');await at("#wake-result b","1");
    await click("#wake-flip");await at("#wake-result b","1");
    await click('[data-wake-k="1"]');await click('[data-wake-mode="nand"]');
    await at("#wake-result b","0");await click("#wake-flip");await at("#wake-result b","1");
    const rewound=await shareFeedback({demo:"wake",mode:"nand",bits:"1101",k:"1",gate:"F",flip:"1"});
    await click('[data-wake-mode="bank"]');await page.goto(rewound);await at("#wake-result b","1");
    await click("#wake-flip");await at("#wake-result b","0");
    await openCircuit("clocks");
    await at("#end","3540");
    await click('[data-ct="3108"]');await at("#c-value","0");await at("#c-action","Zero test");
    await action("next");await time(3324);await action("next");await time(3540);await at("#c-value","0");
    await page.fill("#c-word","++");await click("#c-run");await at("#end","3552");
    await click('[data-ct="3108"]');await at("#c-value","1");
    await click("#c-follow");await time(3324);await at("#c-value","2");
    await action("next");await time(3552);await at("#c-value","1");
    const early=await shareFeedback({demo:"clocks",mode:"zero",word:"++",future:"BP",t:"3552"});
    await page.fill("#c-word","-.");await click("#c-run");assert((await page.textContent("#c-error")).length>0);
    await page.selectOption("#c-mode","square");await at("#end","18912");await setTick(18912);await at("#c-value","1");
    await page.selectOption("#c-mode","countdown");await at("#end","28836");
    await setTick(28068);await at("#c-value","1");await action("next");await time(28452);
    await action("next");await time(28836);await at("#c-value","0");
    await page.selectOption("#c-mode","latch");await at("#end","4200");await setTick(4200);
    await at("#c-value","1");await page.fill("#c-word","14");await click("#c-run");
    await time(0);await action("next");await time(264);await action("next");await time(780);await at("#c-value","1");
    await action("next");await time(1308);await at("#c-value","1");
    await page.selectOption("#c-mode","loop");await click("#c-flip");await time(3852);
    await at("#c-value","1");await click("#c-flip");await at("#c-value","0");
    await page.selectOption("#c-mode","four");await page.fill("#c-word","2c");await click("#c-run");
    await setTick(1764);await at("#c-value","2");await page.selectOption("#c-state","1");
    await time(1740);await at("#c-value","1");
    await page.selectOption("#c-mode","memory");await click("#c-flip");await time(2688);await at("#c-value","1");
    const flipped=await shareFeedback({demo:"clocks",mode:"memory",flip:"1",state:"0",t:"2688"});
    await page.goto(early);await time(3552);await at("#c-value","1");
    await page.goto(flipped);await time(2688);await at("#c-value","1");
    await click("#c-flip");await at("#c-value","0");
    await openCircuit("programs");
    await at("#end","24720");await action("next");await time(6180);await at("#c-value","1");
    await click('[data-ct="12360"]');await at("#c-value","1");
    const branch=await shareFeedback({demo:"programs",mode:"branch",word:"XH",state:"0",t:"12360"});
    await page.fill("#c-word","CX");await click("#c-run");await action("next");await at("#c-value","0");
    await page.goto(branch);await time(12360);await at("#c-value","1");
    const selectProgram=async (mode,t,value)=>{
      await page.selectOption("#c-mode",mode);
      assert.equal(await page.inputValue("#c-mode"),mode);
      await setTick(t);await at("#c-value",value);
    };
    await selectProgram("choose",74568,"0");await page.fill("#c-word","..");await click("#c-run");
    await setTick(74568);await at("#c-value","1");
    await selectProgram("product",294564,"0");await at("#c-action","X × Y = Z");
    await selectProgram("add",31524,"2");await page.selectOption("#c-state","7");
    await at("#c-value","1");await action("prev");await time(31140);await at("#c-value","0");
    await selectProgram("router",49,"100");
    await selectProgram("selector",286,"1");await click("#c-flip");await at("#c-value","0");
    await selectProgram("pulses",4,"1");await action("next");await time(36);await at("#c-value","0");
    await selectProgram("lookup",551890,"0");await page.selectOption("#c-state","7");await at("#c-value","1");
    await click('[data-mask="7"]');assert.equal(await page.inputValue("#c-word"),"6916");
    await action("next");await at("#c-value","0");await click('[data-preset="8000"]');
    assert.equal(await page.inputValue("#c-word"),"8000");
    await selectProgram("paired",4096,"01");await action("prev");await at("#c-value","10");
    await selectProgram("single",2048,"01");await page.selectOption("#c-state","16");await at("#c-value","00");
    await selectProgram("digits",3072,"3");await at("#c-action","Visit digit 3");
    await selectProgram("chain",157,"1");await click("#c-flip");await time(157);await at("#c-value","0");
    await selectProgram("forward",624,"1");await click("#c-flip");await at("#c-value","0");
    await selectProgram("toffoli",3072,"1011");await page.fill("#c-word","E3");await click("#c-run");
    await setTick(3072);await at("#c-value","0011");await setTick(12288);await at("#c-value","1011");
    await selectProgram("five",1028,"00011");await at("#c-action","State 3");
    await selectProgram("tiles",6,"0");await click('[data-opcode="8"]');await time(6);await at("#c-value","1");
    await page.fill("#c-word","GG");await click("#c-run");assert((await page.textContent("#c-error")).length>0);
    await openCircuit("storage");
    await at("#end","8207");
    assert.equal(await page.locator(".store-table button").count(),5);
    await click('.store-table .changed');await time(8198);await at("#c-value","11");
    await click("#c-flip");await time(8198);await at("#c-value","10");
    await click("#share");
    const changedCommand=await page.evaluate(()=>navigator.clipboard.readText());
    await selectProgram("bank",32,"01");await click("#c-flip");await time(32);await at("#c-value","00");
    await selectProgram("reread",9221,"1");await click("#c-flip");await time(9221);await at("#c-value","0");
    await selectProgram("signed",1152,"0");await action("prev");await at("#c-value","-1");
    await selectProgram("seven",6720,"1");await action("next");await time(6832);await at("#c-value","1");
    await selectProgram("actions",271666,"1101");await click('[data-action-code="1F80"]');
    assert.equal(await page.inputValue("#c-word"),"1F80");
    assert.equal(await page.locator("#c-mode option").count(),22);
    for(const [mode,t,normal,flipped] of [
      ["banks",8192,"1111","0100"],["address",16384,"110","001"],["tape",56,"01","10"],
      ["flow",4482,"1","0"],["nor",4038,"1","0"],["choice",2152,"1","0"],["relay",838,"1","0"],
      ["send",31,"1","0"],["coupled",3072,"0100","0111"],["sequence",6,"1011","1000"]]){
      await selectProgram(mode,t,normal);await click("#c-flip");await time(t);await at("#c-value",flipped);
    }
    await selectProgram("scale",384,"0 3");await action("next");await at("#c-value","3 2");
    await selectProgram("archive",68,"111");await action("next");await at("#c-value","00");
    await selectProgram("collision",996,"4");
    await selectProgram("dot",53064,"2");await action("next");await at("#c-value","1");
    await click('[data-revisit="53147"]');await at("#c-value","0");
    await selectProgram("match",2508,"2");await action("next");await at("#c-value","1");
    await selectProgram("alarm",885,"1");await page.selectOption("#c-state","1");await time(885);await at("#c-value","0");
    await openCircuit("growth");
    await at("#end","41");await setTick(41);await at("#c-value","10");
    assert.equal(await page.locator("#c-mode option").count(),258);
    assert.equal(await page.locator(".scan-row").last().locator("span").textContent(),"33222123203121321221211212012133122");
    await page.selectOption("#c-state","0");await time(6);
    assert.equal(await page.locator(".scan-row").first().locator("span").textContent(),"1023301");
    await selectProgram("renew",2089,"11");
    await at(".renew-count","U = 260 · V = 260");
    await click("#c-flip");await time(2089);await at("#c-value","00");
    await at(".renew-count","U = 259 · V = 261");
    await click('.renew-tiles button[data-pass="2080"]');await time(2080);
    await selectProgram("balances",3584,"00");
    await click("#c-flip");await time(3584);await at("#c-value","11");
    await page.selectOption("#c-state","3");await at("#c-value","00");
    await click("#c-flip");await time(3584);await at("#c-value","11");
    await page.fill("#c-word","3/4/6/5");await click("#c-run");await setTick(3584);await at("#c-value","11");
    assert.equal(await page.locator("#c-flip").isVisible(),false);
    await selectProgram("stopcell",485,"0");
    await at("#c-action","The first signal");
    await page.fill("#c-word","1");await click("#c-run");await setTick(485);
    await at("#c-action","No signal, ever");
    await selectProgram("siren",79873,"0");
    await at("#c-action","Flag detected");
    await page.fill("#c-word","0000");await click("#c-run");await setTick(75265);
    await at("#c-action","Ordinary output");
    await selectProgram("bell",65,"1");
    await at("#c-action","A false alarm");
    await setTick(1671969);await at("#c-action","A real marked one");
    await page.fill("#c-word","-");await click("#c-run");await setTick(97);
    await at("#c-action","A false alarm");

    for(const [mode,t,v] of [["drain",303,"0"],["miss2",702,"0000"],["flaglink",20134,"0110"],["dyad",7515,"101000100011111"],["repeater",172018,"0110"],["bitqueue",40761,"11010"],["nandpair",86793,"11010"]])
      await selectProgram(mode,t,v);
    await click('[data-loop-input="0001"]');
    await time(86793);await at("#c-value","01101");
    await click('[data-pass="46085"]');await time(46085);await at("#c-value","00111");
    await selectProgram("drain",303,"0");
    await click('[data-loop-input="011"]');await time(303);
    assert.ok((await page.locator(".send-chart").innerText()).includes("Listening"));
    await selectProgram("qbinary",1319,"1");
    await at("[data-column-state]","First 11101 at 1319");
    await click("#c-flip");await setTick(1319);await at("#c-value","0");
    await at("[data-column-state]","Reading 11100");
    await page.fill("#c-word","0100");await click("#c-run");await setTick(169);
    await at("#c-value","0");await at("[data-clock-news]","Marked read at 169");
    await setTick(1110);await at("[data-column-state]","First 11101 at 1110");
    await selectProgram("qfour",1616,"1");
    await at("[data-column-state]","First 11101 at 1616");
    await click("#c-flip");await setTick(1616);await at("#c-value","0");
    await at("[data-column-state]","Reading 11100");
    await selectProgram("qtrigger",648,"1");
    await at("[data-column-state]","First 11101 at 648");
    await click("#c-flip");await setTick(648);await at("#c-value","0");
    await at("[data-column-state]","Reading 11100");
    await selectProgram("qfree",1385,"1");
    await at("[data-column-state]","First 11101 at 1385");
    await page.fill("#c-word","LIVE/123");await click("#c-run");await setTick(1385);
    await at("[data-column-state]","Reading 11100");
    await click("#c-flip");await setTick(1385);await at("[data-column-state]","First 11101 at 1385");
    await selectProgram("qchord",11098,"1");
    await at("[data-column-state]","First 11101 at 11098");
    await click('[data-board="67/0"]');await time(32);
    await at("[data-column-state]","First 11101 at 32");
    await click('[data-board="63/62"]');await time(10350);
    await at("[data-column-state]","First 11101 at 10350");
    await click('[data-board="63/-"]');assert.equal(await page.inputValue("#c-word"),"63/-");
    await click('[data-board="500"]');await time(5532);
    await at("[data-column-state]","First 11101 at 5532");
    await at("[data-lead-state]","11100 at 5505 · Site 3 broke at 5532");
    await click('.span-chart [data-pass="5505"]');await time(5505);
    await at("[data-lead-bits]","11100");
    await at("[data-lead-state]","11100 at 5505 · Site 3 in 27 ticks");
    await setTick(5504);await at("[data-lead-state]","Watch for 11100 or 01101");
    await page.locator("#span-misses").press("ArrowRight");await time(5543);
    assert.equal(await page.inputValue("#c-word"),"501");
    await click('[data-board="0"]');await time(32);
    await click('[data-board="1006"]');await time(11098);
    await at("[data-lead-state]","11100 at 11071 · Site 3 broke at 11098");
    await click('[data-board="67/66"]');await page.waitForSelector(".choice-bars");
    await selectProgram("qneedle",118,"1");
    await at("[data-direct-tape]","1");
    await at("[data-direct-at]","Turn 3 · tick 118");
    await setTick(1065);await at("[data-column-state]","First 000 at 1065");
    await click('[data-direct-edit="3"]');await time(1065);
    await at("[data-direct-at]","Stopped at 94");
    await at("[data-port-four]","0011");
    await click('[data-tape="1"]');await time(649);
    await at("[data-port-four]","0011");
    await click('[data-direct-edit="0"]');await time(649);
    await at("[data-column-state]","First 000 at 649");
    await selectProgram("qduo",66,"0");
    await at("[data-direct-tape]","0");
    await setTick(114);await at("[data-direct-tape]","ε");
    await setTick(714);await at("[data-column-state]","First 000 at 714");
    await click('[data-direct-edit="1"]');await time(714);await at("[data-port-four]","0011");
    await click('[data-tape="0"]');await time(207);await at("[data-column-state]","First 000 at 207");
    await click('[data-tape="11"]');await time(714);await at("[data-port-four]","0011");
    await selectProgram("forge",1699,"11011110011");await at("[data-forge-tape]","0101");
    await at("[data-forge-reports]","1699");await setTick(2243);await at("[data-forge-reports]","1699, 2243");
    await click('[data-loop-input="010100"]');await time(0);await setTick(1971);await at("#c-value","111010101");
    await at("[data-forge-reports]","Quiet");
    await selectProgram("strip110",18,"101");
    await click('[data-loop-input="001/A"]');await at("#c-value","111");
    await click('[data-strip-row="4"]');await at("#c-value","101");
    await selectProgram("ring110",15,"1101");
    await at('[data-strip-row="2"] span',"0111");
    await click('[data-loop-input="0000/B"]');await time(15);await at("#c-value","0111");
    await click('[data-strip-row="4"]');await time(20);await at("#c-value","1101");
    await selectProgram("pulse110",95,"000");
    await at("[data-watch-hits]","—");
    await setTick(96);await at("[data-watch-value]","0000010");await at("[data-watch-hits]","90");
    await click('[data-loop-input="100000000000"]');await time(108);await at("[data-watch-hits]","—");
    await selectProgram("bell110",17,"000");
    await at('[data-turn="0"] span',"D 1");await at('[data-turn="1"] span',"D ·");
    await setTick(22);await at("[data-watch-value]","000000");await at("[data-watch-hits]","17");
    await at("#c-rows .watch-hint","Match · site -6 · Inspect ↓");
    await setTick(78);await at('[data-turn="1"] span',"D 0");await at("#c-value","010");
    await click('[data-loop-input="111/1"]');await time(39);await at("#c-value","010");
    await at("[data-watch-hits]","—");
    await selectProgram("scan110",236,"1");await at('[data-rs-row="1"]',"1011011101111111");
    await click('[data-rs-in="0"]');await at('[data-rs-row="1"]',"················");
    await selectProgram("fold110",56,"1");await at("[data-rs-site]","-28");
    await selectProgram("twice110",213,"0");await at('[data-rs-row="2"]',"1111110111000001");
    await click('[data-loop-input="00101/X"]');await at("[data-rs-bit]","0 → 1");
    await selectProgram("atlas110",26,"10");await at("[data-rs-bit]","10");
    await click('[data-loop-input="0111/X"]');await at("[data-rs-bit]","00");
    await selectProgram("fold2",957,"0");await at('[data-rs-row="1"]',"1011011101111111");
    await at('[data-rs-row="2"]',"1111110111000001");
    await click('[data-rs-row="2"] [data-pass="57"]');await at("[data-rs-time]","Tick 57");
    await at("[data-rs-site]","-28");
    await selectProgram("fourtag",208611,"0");await at("[data-tag-tape]","110");
    await click('[data-loop-input="00"]');await setTick(76353);await at("[data-tag-miss]","Tick 76353");
    await click('[data-loop-input="10/X"]');await setTick(284964);await at("[data-tag-miss]","Tick 284964");
    await selectProgram("station4",342191,"1");await at('[data-four-slot="0"]',"1");
    await click('[data-loop-input="1100"]');await setTick(140365);await at("[data-four-miss]","Tick 140365");
    await selectProgram("taglink",1698,"1");await at("[data-field-alarm]","Tick 1698");
    await click('[data-loop-input="111/A"]');await setTick(1698);await at("[data-field-alarm]","Quiet");
    await click('[data-loop-input="111/D"]');await setTick(1711);await at("[data-field-alarm]","Tick 1711");
    await selectProgram("poll",217,"0");await at("[data-field-alarm]","Tick 217");
    await click('[data-loop-input="100011"]');await setTick(1894);await at("[data-field-alarm]","Quiet");
    await click('[data-loop-input="000011"]');await setTick(1894);await at("[data-field-alarm]","Tick 1894");
    await selectProgram("rivet",649,"000");await at("[data-field-alarm]","Tick 649");
    await click('[data-loop-input="mute"]');await setTick(649);await at("[data-field-alarm]","Quiet");
    await click('[data-loop-input="loud/X"]');await setTick(701);await at("[data-field-alarm]","Tick 701");
    await selectProgram("thirteen",2880,"0");await at("[data-met-local]","Tick 2880");
    await click('[data-loop-input="0"]');await at("[data-met-local]","Quiet");
    await click('[data-loop-input="0/P220"]');await at("[data-met-local]","Tick 2880");
    await selectProgram("meter",125,"0");await at("[data-met-remote]","Tick 125");
    await click('[data-pin="2"]');await at("[data-met-remote]","Quiet");
    await click('[data-loop-input="111"]');await at("[data-met-remote]","Tick 125");
    await click('[data-loop-input="111/N"]');await at("[data-met-remote]","Tick 125");
    await click('[data-loop-input="111/C"]');await at("[data-met-remote]","Quiet");
    await selectProgram("plane",120,"1");await at("[data-cad-alarm]","Tick 120");
    await click('[data-loop-input="0000/X"]');await at("[data-cad-alarm]","Quiet");
    await selectProgram("recall85",1725,"0");await at("[data-recall-alarm]","Tick 1725");
    await click('[data-loop-input="0/0000111"]');await setTick(1859);await at("[data-recall-state]","1188");
    await click('[data-loop-input="0/0000111/X"]');await at("[data-recall-alarm]","Tick 1859");
    await selectProgram("scanmeter",458661,"0");await at("[data-met-remote]","Tick 458661");
    await at("[data-met-fifo]","00");
    await click('[data-loop-input="11"]');await at("[data-met-remote]","Quiet");
    await at("[data-met-fifo]","1100");
    await click('[data-loop-input="11/X"]');await at("[data-met-remote]","Tick 458661");
    await selectProgram("vote",136514,"0");await at("[data-v-stored]","111");
    await at("[data-v-predict]","0 0 1");await at("[data-v-seen]","00·");
    await click('[data-loop-input="1/HHH/110"]');await setTick(206051);await at("[data-v-status]","Mismatch");
    await click('[data-fault="1"]');await at("[data-v-status]","Match");await at("[data-v-seen]","111");
    await selectProgram("cadence",91,"0");await at("[data-cad-queue]","0101");
    await click('[data-loop-input="0000"]');await setTick(120);await at("[data-cad-alarm]","Tick 120");
    await click('[data-loop-input="0000/X"]');await at("[data-cad-alarm]","Quiet");
    await selectProgram("exchange",770,"0101");await setTick(846);await at("[data-tw-report]","Tick 846");
    await click('[data-loop-input="101"]');await at("[data-tw-report]","Quiet");
    await click('[data-loop-input="101/1"]');await at("[data-tw-report]","Tick 846");
    await selectProgram("repetition",389,"0");await at("[data-rep-first]","Tick 389");
    await click('[data-copy="1"]');await at("[data-rep-raw]","101");await at("[data-rep-first]","Tick 389");
    await click('[data-copy="2"]');await at("[data-rep-raw]","100");await at("[data-rep-first]","Quiet");
    await at("#c-value","1");await click('[data-loop-input="111"]');await at("#c-value","0");
    await click('[data-loop-input="111/6"]');await time(0);
    await click('[data-loop-input="111/6/N"]');await setTick(905);await at("[data-rep-first]","Tick 905");
    await selectProgram("pairfeed",88,"11");await at("[data-pf-queue]","00101");await at("[data-pf-sum]","10");
    await click('[data-loop-input="10"]');await at("[data-pf-saved]","10");await setTick(186);await at("[data-pf-alarm]","Tick 186");
    await click('[data-loop-input="01"]');await at("[data-pf-saved]","01");await at("[data-pf-alarm]","Tick 186");
    await selectProgram("tripwire",904,"0101");
    await selectProgram("tripwire",704,"1");await at("[data-tw-relay]","1");
    await setTick(978);await at("[data-tw-report]","Tick 978");
    await click('[data-loop-input="101"]');await at("[data-tw-report]","Quiet");
    await setTick(1066);await at("[data-tw-report]","Tick 1066");
    await click('[data-loop-input="101/1"]');await at("[data-tw-report]","Tick 978");
    await selectProgram("wheel",429575,"0");await at("[data-wheel-child]","1 → 0 → 0");
    await at("[data-wheel-hit]","Tick 384372");await click('[data-loop-input="10/1"]');
    await at("[data-wheel-child]","1 → 0 → 1");await at("[data-wheel-hit]","Quiet");
    await selectProgram("holly",210058,"0");await at("[data-six-status]","Missing high");
    await at("[data-six-tape]","ε");await at("[data-six-start]","Tick 209732");
    await setTick(227811);await at("[data-six-word]","Tick 227811");
    await click('[data-loop-input="111"]');await at("[data-six-tape]","01");
    await at("[data-six-word]","Quiet");await click('[data-six-offset="1291"]');await time(210058);
    await at("#c-value","1");await at("[data-six-status]","In phase");
    await selectProgram("triplet",11,"10010");
    await at("[data-loop-act]","Pop + write 01");
    await setTick(22);await at("[data-loop-tape]","001");await at("[data-loop-third]","1");
    await setTick(76);await at("[data-loop-hit]","Tick 76");
    await click('[data-loop-input="011"]');await time(0);
    await click('[data-loop-input="011/24"]');await time(11);await at("[data-loop-tape]","11");
    await setTick(22);await at("[data-loop-tape]","1");
    await setTick(54);await at("[data-loop-hit]","Tick 54");
    await click('[data-loop-input="LIMIT"]');await time(0);await at("[data-limit-read]","00");
    await setTick(66);await at("[data-limit-read]","11");
    await selectProgram("loopback",11,"11111");
    await at("[data-loop-act]","Pop + write 11");
    await setTick(22);await at("[data-loop-tape]","11");
    await click('[data-loop-input="01/23"]');await time(22);
    await setTick(33);await at("[data-loop-tape]","0");
    await setTick(65);await at("[data-loop-hit]","Tick 65");
    await click('[data-loop-input="10"]');await time(0);
    await setTick(43);await at("[data-loop-hit]","Tick 43");
    await selectProgram("reel",442,"10");
    await at('[data-symbol="0"]',"Read 0");await at('[data-symbol="442"]',"Read 1");
    await setTick(443);await at("[data-reel-phase]","Between reads");
    await setTick(2210);await at('[data-log="0"]',"10110");await at('[data-symbol="0"]',"End");
    await selectProgram("qreturn",1168,"1101101101010000");
    await at("[data-return-bits]","1101101101010000");
    await setTick(1192);await at("#c-value","0110");
    await setTick(1297);await at("[data-return-stage]","1 / 3 hops");
    await click('[data-return-choice="3/0"]');await time(1556);await at("[data-port-four]","0011");
    await click('[data-return-choice="3"]');await time(1168);
    await click('[data-return-choice="BUILD"]');await time(0);await at("[data-return-stage]","117 / 141 ready");
    await setTick(128);await at("[data-return-stage]","Waiting");
    await setTick(19486);await at("[data-column-state]","First 000 at 19486");
    await selectProgram("qflag",170,"0110");
    await at("[data-flag-live]","0110");
    await click('[data-flag-bit="2"]');await time(1169);await at("[data-port-four]","0011");
    await click('[data-flag-bit="2"]');await at("[data-column-state]","First 000 at 1169");
    await click('[data-flag-choice="RULE"]');await at("[data-port-four]","0011");
    await setTick(170);await at("[data-flag-live]","0110");
    await selectProgram("qport",3431,"0010");
    await at("[data-column-state]","First 000 at 3431");
    await at("[data-port-two]","00");await at("[data-port-three]","000");
    await at("[data-port-four]","0010");await at("[data-newer]","0110101111000");
    await click('[data-port="2/0"]');await time(3431);
    await at("[data-port-four]","0011");await at("[data-port-two]","01");
    await at("[data-newer]","0110101111001");
    await click("#c-flip");await time(1728);await at("[data-column-state]","First 000 at 1728");
    await click('[data-port="2/1"]');await time(3431);
    await page.locator("#port-depth").press("ArrowRight");await time(5108);
    assert.equal(await page.inputValue("#c-word"),"3/1");
    await click('[data-port="391"]');await time(5108);
    await page.locator("#port-depth").press("ArrowRight");await time(5121);
    await click('[data-port="0"]');await time(25);
    await click('[data-port="2048"]');await time(26649);
    await at("[data-column-state]","First 000 at 26649");
    await selectProgram("qpocket",3272,"0");
    await at("[data-clock-news]","Queue 1 · last test at site 32402");
    await setTick(69592);
    await at("[data-column-state]","First 00 at 69592");
    await at("[data-chorus]","10100");
    await at("[data-beat]","First break · 69581 → 69592 · 1 became 0");
    await setTick(69597);await at("#c-value","1111");await at(".station-input p","Report · 1 so far");
    await at("[data-chorus]","10000");await at("[data-heard]","Outside cycle · report at 69597");
    await setTick(69599);await at("#c-value","1000");await at(".station-input p","Report · 2 so far");
    await click("#c-flip");await setTick(69592);
    await at("[data-column-state]","Waiting");
    await selectProgram("qstop",1008,"0");
    await at("[data-column-state]","Two zeros");
    await setTick(1009);await at("[data-column-state]","First 000 at 1009");
    await click("#c-flip");await setTick(1031);
    await at("[data-column-state]","First 000 at 1031");
    await selectProgram("qmatch",18078,"1");
    await at("[data-replies]","0 1");
    await at("[data-reply-one]","111001");
    await click("#c-flip");await setTick(18078);await at("[data-replies]","1 0");
    await selectProgram("qislands",2718,"1");
    await at("[data-reply-state]","Hit · 1");
    await setTick(3678);await at("[data-reply-state]","Miss · 0");
    await selectProgram("qspruce",6255,"0111110101110100011");
    await selectProgram("qsum",20,"01");
    await selectProgram("qcompare",46,"0");
    await selectProgram("qsplit",5236,"1");
    await selectProgram("qpace",60578,"01");
    for(const [mode,t,v] of [["qreader",30977,"1"],["qalias",409600,"001"],["qpanel",310,"1100"],["qcut",4600,"1100"],["qgrove",26908,"1100"]]){
      await selectProgram(mode,t,v);
      if(mode==="qreader")await at("[data-count]","25");
      if(mode==="qpanel"){
        await setTick(324);await at("[data-column-state]","One zero");
        await setTick(325);await at("[data-column-state]","First 00 at 325");
        await at("[data-beat]","First break · 314 → 325 · 1 became 0");
        await click("#c-flip");await setTick(326);await at("#c-value","0010");
      }
    }
    for(const [mode,t,v] of [["qduet",2936,"1011000100000"],["qmast",3733,"0010001101100010101"],["qrunway",27326,"1010001110011100"],["qendless",4914,"0"],["qcanopy",33533,"1101101101010000"],["qrestore",33415,"1101101101010000"],["qfork",770,"1"],["racorn",42,"0111"],["bwell",588,"1"],["bchain2",1903,"0"],["rpair",22,"10"]]){
      await selectProgram(mode,t,v);
      if(mode==="qduet"){
        await click("#c-flip");await setTick(221);await at("#c-value","1011000100000");
        await setTick(2936);assert.notEqual((await page.locator("#c-value").innerText()).trim(),"1011000100000");
      }
      if(mode==="bchain2"){
        await click("#c-flip");await setTick(1903);await at("#c-value","1");
      }
    }
    for(const [mode,t,v] of [["qgrow",63810,"1"],["qlane",63834,"1101101101010000"],["qretry",790,"0"],["qseed",7090,"011010111010000011000011"],["qspan",7701,"0011"],["qfront",643,"01101101101010000"],["rdrum",546,"11001"],["rlive",186,"101"],["btwist",71196,"01"],["btorch",47678,"00"]]){
      await selectProgram(mode,t,v);
      if(mode==="qgrow"){
        await click("#c-flip");await setTick(63810);await at("#c-value","01101010101");
      }
      if(mode==="rdrum"){
        await click("#c-flip");await time(452);await at("#c-value","1");
      }
      if(mode==="btwist"){
        await click("#c-flip");await setTick(616);await at("#c-value","0");
      }
    }
    await selectProgram("qecho",39346,"0");
    await selectProgram("qdock",33202,"0");
    await selectProgram("qbeat",24783,"01");
    await selectProgram("qgap",3,"01");
    await selectProgram("bocto",799,"01");
    await selectProgram("bquint",443,"1");
    await selectProgram("rrail",1088,"0");
    await click("#c-flip");await setTick(340);await at("#c-value","1");
    await selectProgram("qdirect",514,"1");
    await selectProgram("qchild",98,"1");
    await selectProgram("qswap",499,"0011");
    await selectProgram("qsync",6682,"000111");
    await selectProgram("qthree",23,"01");
    await selectProgram("bglimpse",598,"01");
    await click("#c-flip");await setTick(598);await at("#c-value","00");
    await selectProgram("bselect",5954,"01");
    await selectProgram("bpair",5956,"01");
    await click("#c-flip");await setTick(5956);await at("#c-action","No report, ever");
    await selectProgram("qpriority",970,"01");
    await click("#c-flip");await time(1075);await at("#c-action","No report at either station");
    await selectProgram("qcommon",892,"01");
    await selectProgram("qcopy",55509,"01");
    await setTick(6578);await at("#c-value","0");
    await click("#c-flip");await time(6578);await at("#c-value","1");
    await setTick(55509);await at("#c-value","01");
    await selectProgram("bdot",1631,"01");
    await selectProgram("bedge",560,"01");
    await selectProgram("bcollide",3549,"01");
    await selectProgram("bcut",1912,"010101");
    await selectProgram("qcanal",1529,"01");
    await setTick(1142);await at("#c-action","Packet at site 123");
    await click("#c-flip");await time(1532);await at("#c-action","Silent at every distance");
    await selectProgram("qnor",1800,"0011");
    await setTick(106);await at("#c-value","00");
    await page.fill("#c-word","01");await click("#c-run");await setTick(128);
    await at("#c-action","A real mark was missed");
    await selectProgram("qrearm",976,"00101010111");
    await page.fill("#c-word","0");await click("#c-run");await setTick(1296);
    await at("#c-action","A false alarm on tape 0");
    await setTick(1300);await at("#c-value","001001010");
    await selectProgram("bgrow",4301,"11101");
    await setTick(4330);await at("#c-value","0011");
    await selectProgram("sparse",29784,"0010101101010");
    await selectProgram("qtwin",11250,"000101101");
    await click("#c-flip");await time(9740);await at("#c-action","No future alarm");
    await selectProgram("brelay",2024,"0");
    await setTick(2042);await at("#c-value","0011");
    await click("#c-flip");await time(2053);await at("#c-value","0011");
    await selectProgram("qswitch",1679,"0011");
    await click("#c-flip");await time(1690);await at("#c-action","The guard stays silent");
    await selectProgram("batch",17601,"01");
    await setTick(14896);await at("#c-value","11");
    await setTick(14900);await at("#c-value","0");
    await page.fill("#c-word","101/11   1111/1111");await click("#c-run");await setTick(19860);
    await at("#c-action","Every record passed");assert.equal(await page.inputValue("#c-word"),"101/11 1111/1111");
    await selectProgram("shutter",888,"0");
    await page.fill("#c-word","6/6");await click("#c-run");await setTick(961);await at("#c-value","1");
    await selectProgram("bstation",396,"011");
    await click("#c-flip");await time(2830);await at("#c-value","00");
    await page.fill("#c-word","10");await click("#c-run");await setTick(3880);await at("#c-value","00");
    await click("#c-flip");await time(3110);await at("#c-value","01");
    await selectProgram("qcycle",2140,"01");
    await click("#c-flip");await time(5520);await at("#c-value","00");
    await click("#c-flip");await time(2140);await at("#c-value","01");
    await page.fill("#c-word","10");await click("#c-run");await setTick(3330);
    await at("#c-action","Quiet forever");
    await selectProgram("qfirst",14180,"0");
    await selectProgram("qsieve",3036,"0");
    await click("#c-flip");await time(4180);await at("#c-action","No future match");
    await selectProgram("aperture",235,"01");
    await click("#c-flip");await time(238);await at("#c-value","01");
    await selectProgram("qcontact",134155,"01");
    await click("#c-flip");await time(134154);await at("#c-value","0");
    await setTick(134214);await at("#c-action","Permanent silence");
    await selectProgram("tagmark",4704,"1");
    await setTick(29280);assert.match(await page.textContent(".round-detail"),/Marked/);
    await page.fill("#c-word","000");await click("#c-run");await setTick(4704);await at("#c-value","1");
    await selectProgram("tagqueue",522496,"1");
    await click('.round-list [data-pass="12544"]');await time(12544);
    await page.selectOption("#c-state","1");await page.fill("#c-word","10");
    await click("#c-run");await setTick(65792);await at("#c-value","1");
    assert.match(await page.textContent(".round-detail"),/Result 00/);
    await selectProgram("tide",67,"11");
    await page.selectOption("#c-state","1");await time(67);await at("#c-value","01");
    await selectProgram("walk",144,"01");
    await click("#c-flip");await time(144);await at("#c-value","10");
    await selectProgram("slots",141,"0");
    await click("#c-flip");await time(141);await at("#c-value","1");
    await selectProgram("reclaim",141,"1");
    await click("#c-flip");await time(141);await at("#c-value","0");
    await selectProgram("threegate",1330,"0");
    await click("#c-flip");await time(1330);await at("#c-value","1");
    await selectProgram("equity",3912,"1");
    await click("#c-flip");await time(3912);await at("#c-value","0");
    await click("#c-flip");await page.selectOption("#c-state","1");await time(3912);await at("#c-value","0");
    await selectProgram("sweepread",33312,"0");
    await click("#c-flip");await time(33312);await at("#c-value","1");
    await selectProgram("tritloop",12512,"1");
    await click("#c-flip");await time(12512);await at("#c-value","0");
    await selectProgram("gray",224,"1");
    await click("#c-flip");await time(224);await at("#c-value","0");
    await selectProgram("deck",832,"1");
    await page.selectOption("#c-state","1");await time(832);await at("#c-value","0");
    await selectProgram("listen",256,"10101100");
    await at(".listen-count","1 word left");
    await click('.listen-tiles button[data-pass="12"]');await time(12);
    await page.selectOption("#c-state","1");await time(12);await at("#c-value","1");
    await selectProgram("twowrites",32,"0100");
    await action("next");await time(64);await at("#c-value","1111");
    await selectProgram("routed",2048,"11");
    await action("next");await time(2063);await at("#c-value","1");
    await click('.round-list button[data-pass="4096"]');await at("#c-value","0");
    await page.fill("#c-word","10/01");await click("#c-run");
    await setTick(2048);await at("#c-value","00");
    await selectProgram("glider",396,"1");
    await selectProgram("seam",595,"0");
    await setTick(970);await at("#c-value","1");
    await selectProgram("duplex",930,"11010101000");
    await at("#c-action","Zero signal");await at("#c-state-label span","Direction");
    await page.selectOption("#c-state","0");await setTick(930);
    await at("#c-action","Count -6");
    await selectProgram("fourkey",512,"0010");
    await at("#c-state-label span","DBAC");
    await setTick(8192);await at("#c-value","1000");
    await page.fill("#c-word","0000");await click("#c-run");await setTick(512);await at("#c-value","1000");
    await selectProgram("carryscan",11,"0");
    await action("next");await time(12);await at("#c-value","1");
    await action("next");await time(16);await at("#c-value","0");
    await selectProgram("walltest",6,"1001010");await at("#c-action","First report");
    await selectProgram("rayread",871,"00");
    assert.deepEqual(await page.locator("#c-state option").allTextContents(),["1","3"]);
    await page.selectOption("#c-state",{value:"1"});await time(2367);await at("#c-value","01");
    await click('.round-list button[data-pass="61638"]');await at("#c-action","Permanent silence");
    await page.selectOption("#c-state","0");await time(60083);await at("#c-action","First report");
    await selectProgram("writeback",351,"10");
    await click("#c-flip");await time(44);await at("#c-value","0");
    await click("#c-flip");await time(44);await at("#c-value","1");
    await page.selectOption("#c-state","1");await click("#c-flip");
    await time(22);await at("#c-value","0");
    await selectProgram("shuttle",1459,"1");await click("#c-flip");await time(1459);await at("#c-value","0");
    await setTick(2181);await at("#c-action","Read A at site 58");
    await selectProgram("ribbon",808,"01");await click("#c-flip");await time(808);await at("#c-value","11");
    await action("next");await time(809);await at("#c-value","0");
    await selectProgram("mxprogram",101,"00001");
    await page.fill("#c-word","E/100");await click("#c-run");await setTick(50);await at("#c-value","11000");
    await selectProgram("mxloop",84,"00");await click("#c-flip");await time(84);await at("#c-value","11");
    await selectProgram("mxalarm",3233,"00001");await at(".round-clock","Step 30 / 38");
    await setTick(3234);await at("[data-column-state]","First 111001 at 3234");
    await setTick(3342);await at("[data-clock-news]","Reports so far · 2 · Break at 3234");
    await page.fill("#c-word","28");await click("#c-run");await setTick(3125);await at("#c-value","00001");
    for(const [mode,t,normal,flipped] of [
      ["fresh",281,"0101","0011"],["couple",468,"10","01"],["boundary",314,"1","0"],["echo",92,"10","11"],
      ["edge",22,"0","1"],["append",7128,"0","1"],["retain",512,"010","000"],
      ["fuse",289,"011","001"],["marker",13500,"001","101"],["capture",19266,"1","0"],
      ["dispatch",160,"00","11"],["sweeps",491,"0","1"],["twice",43,"10","01"],["wave",65,"11","10"],
      ["dual",475,"10","00"],["rotor",8190,"101","010"]]){
      await selectProgram(mode,t,normal);await click("#c-flip");await time(t);await at("#c-value",flipped);
    }
    for(const [mode,t,normal,flipped] of [
      ["quadpair",5992,"0","1"],["quadrecall",3816,"0","1"],["quadlag",14960,"1","0"],
      ["speednand",630,"10","11"],["vault",1496,"010","011"],["sampler",108,"1","0"],
      ["journey",4080,"1","0"],
      ["counterflip",157,"0","1"],["drive",6000,"1","0"],["bankflip",45,"110","111"],
      ["remote",3299,"1","0"],["quad",1123,"1","0"],["radial",173,"01","10"],
      ["pace",28,"0","1"],["switch",16,"011","111"],["contact",17968,"0","1"]]){
      await selectProgram(mode,t,normal);await click("#c-flip");await time(t);await at("#c-value",flipped);
    }
    await selectProgram("remote",3299,"1");await page.selectOption("#c-state","1");await at("#c-value","0");
    assert.ok(await page.locator("#c-flip").isHidden());
    await selectProgram("unary",268,"0");await at("#c-live h3 b","0");
    await click('[data-revisit="28"]');await time(28);await at("#c-live h3 b","3");
    assert.equal(await page.locator(".count-grid .unit").count(),3);
    await page.fill("#c-word","4");await click("#c-run");await setTick(336);await at("#c-action","Silent forever");
    await selectProgram("handoff",205,"0");await action("next");await at("#c-value","1");
    await selectProgram("policy",157,"0");await at("#c-live h3 b","2");
    await selectProgram("dualread",5700,"11");
    await selectProgram("third",5800,"10");
    await selectProgram("bankroute",6090,"0");
    await selectProgram("bankpoll",45,"111");
    await selectProgram("timed",339,"0");
    await click('#c-lessons a[href*="word=38"]');await time(331);await at("#c-value","1");
    await selectProgram("transit",1345,"110101001");
    await selectProgram("dyadic",1292,"100");
    await selectProgram("ripple",2048,"111");
    for(const [mode,t,normal,flipped] of [
      ["borrow",685,"0","1"],["addressed",3027,"11","01"],["quarter",424,"1","0"],["far",330,"1","0"]]){
      await selectProgram(mode,t,normal);await click("#c-flip");await time(t);await at("#c-value",flipped);
    }
    for(const [mode,t,other,normal,flipped] of [
      ["marked",117,37,"1","0"],["outpost",613,573,"0","1"],
      ["remotegate",437,717,"0","1"],["returnline",485,413,"1","0"]]){
      await selectProgram(mode,t,normal);await click("#c-flip");await time(other);await at("#c-value",flipped);
    }
    await selectProgram("borrow",1728,"0");await at("#c-live h3 b","100111");
    await click("#c-flip");await setTick(1728);await at("#c-live h3 b","101011");
    await selectProgram("distance",360,"01");
    await selectProgram("compass",2691,"1");
    await click('#c-lessons a[href*="word=13%2F1101"]');await time(2690);await at("#c-value","101");
    await action("next");await time(2691);await at("#c-value","0");
    await selectProgram("counted",684,"2");await at("#c-live h3 b","Trit 2");
    await click('[data-route="0"]');await time(684);await at("#c-value","0");
    await click('[data-route="1"]');await time(684);await at("#c-value","2");
    await click(".ct-register button:last-child");await time(2865);await at("#c-live h3 b","Accept");
    await click("#c-flip");await time(684);await at("#c-value","1");
    await setTick(2865);await at("#c-live h3 b","Reject");
    await selectProgram("vault",1496,"010");await at(".round-list button:nth-child(2) b","0");
    await click(".round-list button:first-child");await time(748);await at("#c-value","011");
    await click("#c-flip");await time(1496);await at(".round-list button:nth-child(2) b","1");
    await selectProgram("sampler",108,"1");await at(".round-list button:first-child b","0");
    await click(".round-list button:nth-child(2)");await time(138);await at("#c-value","11");
    await selectProgram("quadops",4352,"1");
    await selectProgram("cues",4,"0");
    await selectProgram("lasting",234,"1");await page.selectOption("#c-state","1");await at("#c-value","0");
    await selectProgram("cascade",78072,"0");await at('.quad-read[data-rc="2/1"] b',"0");
    await click('.quad-read[data-rc="0/0"]');await time(7616);await at("#c-value","1");
    await click('.quad-read[data-rc="0/1"]');await time(15776);await at("#c-value","0");
    await click('.quad-read[data-rc="0/2"]');await time(20136);await at("#c-value","1");
    await setTick(78336);await at(".quad-alarm","First report · 78336");
    await click("#c-flip");await time(78072);await at("#c-value","1");await at('.quad-read[data-rc="0/0"] b',"1→0");
    await setTick(78880);await at(".quad-alarm","No report this cycle");
    await selectProgram("dfa",18390,"1");await at(".duet-verdict","Accepted");
    await click(".duet-line button:nth-child(6)");await time(15350);await at("#c-value","3");
    await at(".duet-rule span","Found 101");
    await page.fill("#c-word","00100");await click("#c-run");await setTick(18390);
    await at(".duet-verdict","Rejected");await at("#c-value","0");
    await selectProgram("duetgates",3190,"1");await click("#c-flip");await time(3190);
    await at("#c-value","2");await click(".duet-line button:last-of-type");await time(9270);
    await selectProgram("duetloop",3310,"2");await click("#c-flip");await time(3310);
    await at("#c-value","0");
    await selectProgram("duetwatch",16780,"0");await at(".duet-verdict","Silent");
    await click("#c-flip");await time(16721);await at("#c-value","01");
    await selectProgram("gatepair",11489,"1");await at("#c-live h3 b","1886975");
    await at(".write-report","Report · 11489");await click(".write-gate:first-of-type");await time(6221);
    await at("#c-value","0");await click("#c-flip");await time(11489);
    await at("#c-value","0");await at(".write-report","Silent");
    await click(".write-gate:last-of-type");await time(11489);
    await selectProgram("writegate",6221,"0");await click("#c-flip");await time(6221);
    await at("#c-value","1");await at(".write-report","Report · 6221");
    await selectProgram("write",8855,"1");await click(".write-slots>div:nth-child(3) .write-op");
    await time(5268);await at("#c-value","S");
    await selectProgram("scanner",29927,"1");await at("#c-live h3 b","1859");
    await click('[data-goal="11"]');await time(29927);await at("#c-value","0");
    await click('[data-goal="11"]');await at("#c-value","1");
    await click('[data-pass="953"]');await time(953);await at("#c-value","0");
    await click('#c-lessons a[href*="word=000000000001"]');await time(29927);
    await at("#c-live h3 b","19449");await at("#c-value","1");
    await selectProgram("scanraw",3587,"1");await click("#c-flip");await time(3587);
    await at("#c-value","0");await at('[data-pass="1791"]',"0");
    await selectProgram("junction",4141,"1 = 1");
    await click(".j-triangle button:last-child");await time(4145);await at("#c-value","1");
    await click('#c-lessons a[href*="word=1%2F2"]');await time(4141);await at("#c-value","1 < 2");
    await selectProgram("eqcounter",4983,"1");await at(".j-count button b","1");
    await click("#c-flip");await time(4983);await at(".j-count button b","0");
    await click(".j-count button:last-child");await time(9083);await at("#c-value","0");
    await selectProgram("port",671,"1");await click("#c-flip");await time(1509);await at("#c-value","0");
    await selectProgram("fourpass",1566,"111111");await at(".j-words button:last-child","1");
    await click("#c-flip");await time(116);await at("#c-value","11");
    await setTick(1554);await at("#c-value","111110");
    await selectProgram("twopass",1272,"111111");await click("#c-flip");await time(204);await at("#c-value","····11");
    for(const [mode,t,v,w] of [["rate",390,"0","1"],["rhythm",808,"00","01"],["stagger",568,"1","0"]]){
      await selectProgram(mode,t,v);await click("#c-flip");await time(t);await at("#c-value",w);
    }
    await selectProgram("compose",60,"0");
    await at(".flow-row button:first-child b","0");
    await click(".flow-row button:last-child");await time(140);await at("#c-value","1");
    await click("#c-flip");await time(100);await at("#c-value","00");
    await at(".flow-row button:nth-child(2) b","1");
    await page.selectOption('[data-flow="h"]',"7");await time(0);
    assert.equal(await page.inputValue("#c-word"),"6/7/A");
    await page.selectOption('[data-flow="reuse"]',"B");
    assert.equal(await page.inputValue("#c-word"),"6/7/B");
    await selectProgram("outputs",236,"0");await setTick(268);await at("#c-value","1");
    await selectProgram("travelpair",3807,"10");
    await selectProgram("frontnor",3893,"10");
    await selectProgram("reload",2900,"01");await at("#c-action","Use the saved bit");
    assert.equal(await page.locator(".gate-bank button").count(),16);
    await click('.gate-bank [data-gate="8"]');await time(2694);await at("#c-value","1");
    await action("next");await time(2900);await at("#c-value","11");
    await selectProgram("recall",300,"1");await click("#c-flip");await time(700);await at("#c-action","Silent forever");
    await selectProgram("quick",136,"0000");await click("#c-flip");await time(136);await at("#c-value","1010");
    await selectProgram("mini",140,"0");await click("#c-flip");await at("#c-value","1");
    await selectProgram("live",155,"0");await click("#c-flip");await at("#c-value","1");
    await selectProgram("adder",23878,"1");await at("#c-action","AND · carry");
    await selectProgram("tasks",6001,"01");
    await selectProgram("watch",240,"01");
    await at("#c-live .row span","First match at tick 240");
    await click('[data-pass="12"]');await time(12);await at("#c-inspect","Tick 12 ↗");
    await click('[data-pass="124"]');await time(124);await at('[data-pass="124"]',"99");
    await click("#c-flip");await time(140);await at("#c-live .row span","Silent forever from tick 140");
    await at('[data-pass="124"]',"59");
    await click('.revisit-list a[href*="882A2"]');await time(72);await at("#c-live .row span","Silent forever from tick 72");
    await setTick(68);await at("#c-live .row span","Silence proved at tick 68");
    await click('.revisit-list a[href*="7A55B613"]');await time(580);await at("#c-live .row span","First match at tick 580");
    await click('.revisit-list a[href*="3D2ADB09"]');await time(604);await at("#c-live .row span","Silence proved at tick 604");
    await selectProgram("watchgate",52,"01");await page.selectOption("#c-state","3");await time(52);
    assert.match(await page.textContent("#c-live .row span"),/^Silent forever/);
    await selectProgram("fork",44,"1");await setTick(377);await at("#c-value","0");
    await selectProgram("sensor",5228,"1");await at("#c-live .row span","1 report");
    await click('[data-pass="379"]');await time(379);await at("#c-value","0");
    await page.selectOption("#c-state","0");await at("#c-value","1");
    await selectProgram("balance",18873,"0");await action("next");await time(18890);
    await selectProgram("tables",5604,"10");
    await selectProgram("trip",3910,"1");await page.selectOption("#c-state","0");await at("#c-value","0");
    await selectProgram("retain",620,"011");
    await click("#c-flip");await time(512);
    await shareFeedback({demo:"growth",mode:"retain",flip:"1",state:"0",t:"512"});

    await page.goto(changedCommand);await time(8198);await at("#c-value","10");
    await action("next");await time(8201);await at("#c-value","11");
    await at('nav a[href="#proof"]',"Universality");
    await click('nav a[href="#proof"]');
    await page.waitForSelector(".proof-route");
    const routesInOrder=["tags","counters","words","memory","complexity","simulation","arithmetic","misc"];
    const routesShown=()=>page.locator(".proof-route:visible").evaluateAll(nodes=>nodes.map(el=>el.dataset.route));
    assert.deepEqual(await routesShown(),routesInOrder);
    assert.deepEqual(await page.locator(".proof-route").evaluateAll(cards=>cards.map(card=>card.querySelectorAll(".proof-gaps li").length)),[4,3,3,3,3,3,3,0]);
    const total=await page.locator(".done").count();
    await at("#proof-matches",total+" results across all groups");
    assert.match(await page.textContent(".progress"),/4 × 123⁸⁷/);
    assert.match(await page.textContent(".headline"),/A mark at 1,671,969/);
    const leanArea='[data-route="tags"] .proof-results';
    const results=page.locator(leanArea);
    assert.equal(await results.getAttribute("tabindex"),"0");
    const listState=()=>results.evaluate(el=>[el.scrollTop,el.clientHeight,el.scrollHeight,el.scrollWidth-el.clientWidth]);
    const [,height,content,spill]=await listState();
    assert.ok(height<=292&&height<content&&spill<=1);
    await results.focus();
    await page.keyboard.press("End");
    await page.waitForFunction(sel=>{const el=document.querySelector(sel);return el.scrollTop+el.clientHeight>=el.scrollHeight-1;},leanArea);
    const [position]=await listState();
    await page.fill("#find-results","ForwardBell");
    assert.equal((await listState())[0],0);
    await page.fill("#find-results","");
    assert.equal((await listState())[0],position);
    await results.evaluate(el=>el.scrollTop=0);
    await click(".proof-topic > summary");
    await click(".proof-item > summary");
    assert.match(await page.getAttribute(".proof-item[open] .source","href"),/\/Rule30\/.+\.lean#L\d+$/);
    await page.fill("#find-results","ForwardBell");
    await at("#proof-matches","1 of "+total+" results");
    assert.deepEqual(await routesShown(),["tags"]);
    assert.equal(await page.getAttribute(".proof-item:visible","data-module"),"ForwardBell");
    await page.fill("#find-results","no-such-theorem");
    assert(await page.isVisible("#no-results"));
    await click("#no-results button");
    assert.deepEqual(await routesShown(),routesInOrder);
    assert.equal(await page.locator(".proof-topic[open] .proof-item[open]:visible").count(),1);
    await page.fill("#find-results","ForwardBell");
    await click('a[data-jump="memory"]');
    await page.waitForSelector("#title-memory:focus");
    assert(page.url().endsWith("#proof?route=memory"));
    assert.equal(await page.inputValue("#find-results"),"");
    await page.setViewportSize({width:360,height:800});
    await click('[data-route="memory"] .proof-top');
    await page.waitForFunction(()=>location.hash==="#proof"&&window.scrollY===0);
    await click('a[data-jump="simulation"]');
    await page.waitForSelector("#title-simulation:focus");
    assert.match(await page.textContent('[data-route="simulation"]'),/External theorem · Rule 110 universality/);
    assert.equal(await page.locator('[data-route="simulation"] .proof-item').count(),60);
    await page.fill("#find-results","Carousel.diagnostic");
    await at("#proof-matches","1 of "+total+" results");
    assert.deepEqual(await routesShown(),["simulation"]);
    await click('a[data-jump="misc"]');
    await page.waitForSelector("#title-misc:focus");
    await page.goto(base+"#proof?route=counters");
    await page.waitForSelector("#title-counters:focus");
    assert.equal(await page.locator(".proof-topic[open]").count(),1);
    const routes=["circuits",
      "circuits?demo=counters&mode=joint&x=65535&y=65535&t=12",
      "circuits?demo=counters&mode=early&x=0&y=0&edit=x&t=7",
      "circuits?demo=counters&mode=return&x=4&y=1&edit=transfer&t=768",
      "circuits?demo=counters&mode=return&x=6&y=5&edit=drain&t=2832",
      "circuits?demo=counters&mode=beat&x=0&y=2&t=512",
      "circuits?demo=counters&mode=beat&x=31&y=31&edit=sign&t=43",
      "circuits?demo=counters&mode=fold&x=3&y=9&edit=w1&t=713",
      "circuits?demo=counters&mode=fold&x=9&y=9&edit=w4&t=41212",
      "circuits?demo=counters&mode=fixed&x=3&y=1&edit=w1&t=585",
      "circuits?demo=counters&mode=fixed&x=0&y=0&t=0",
      "circuits?demo=counters&mode=nine&x=2&y=0&t=1157",
      "circuits?demo=counters&mode=nine&x=2&y=2&program=carryOne,swap,inc.Y,sub,fill,move,branch,packed&t=4511",
      "circuits?demo=growth&mode=grow&word=310230000120&state=7&t=48",
      "circuits?demo=growth&mode=recall&t=300",
      "circuits?demo=growth&mode=twowrites&t=64",
      "circuits?demo=growth&mode=routed&t=2063",
      "circuits?demo=growth&mode=glider&t=0",
      "circuits?demo=growth&mode=seam&word=11/010100111001&t=3280",
      "circuits?demo=growth&mode=duplex&state=1&word=-4&t=1240",
      "circuits?demo=growth&mode=fourkey&t=8192",
      "circuits?demo=growth&mode=carryscan&t=12",
      "circuits?demo=growth&mode=walltest&word=0&t=4096",
      "circuits?demo=growth&mode=renew&t=2089",
      "circuits?demo=growth&mode=renew&word=385/386&state=1&flip=1&t=6185",
      "circuits?demo=growth&mode=balances&t=1493",
      "circuits?demo=growth&mode=balances&word=5/4/10/9&state=3&flip=1&t=5632",
      "circuits?demo=growth&mode=bell&t=1671969",
      "circuits?demo=growth&mode=bell&word=-&t=97",
      "circuits?demo=growth&mode=stopcell&word=1&t=485",
      "circuits?demo=growth&mode=siren&t=79873",
      "circuits?demo=growth&mode=qcontact&t=134155",
      "circuits?demo=growth&mode=tagqueue&word=10&state=1&t=65792",
      "circuits?demo=growth&mode=tagmark&word=000&t=4704",
      "circuits?demo=growth&mode=tide&word=32/1101&state=1&t=1369",
      "circuits?demo=growth&mode=walk&flip=1&t=144",
      "circuits?demo=growth&mode=slots&word=15&t=10304",
      "circuits?demo=growth&mode=reclaim&flip=1&t=141",
      "circuits?demo=growth&mode=threegate&word=101/16384&state=1&t=104076",
      "circuits?demo=growth&mode=equity&word=1/0&flip=1&t=3912",
      "circuits?demo=growth&mode=sweepread&word=5/6&t=145344",
      "circuits?demo=growth&mode=tritloop&word=2/2&t=12512",
      "circuits?demo=growth&mode=gray&word=0/2&t=49664",
      "circuits?demo=growth&mode=listen&t=256",
      "circuits?demo=growth&mode=deck&t=832",
      "circuits?demo=growth&mode=writeback&t=351",
      "circuits?demo=growth&mode=writeback&state=1&flip=1&t=22",
      "circuits?demo=growth&mode=shuttle&flip=1&t=2181",
      "circuits?demo=growth&mode=rayread&state=1&t=2367",
      "circuits?demo=growth&mode=ribbon&t=808",
      "circuits?demo=growth&mode=mxprogram&t=101",
      "circuits?demo=growth&mode=mxloop&t=246",
      "circuits?demo=growth&mode=mxalarm&t=3233",
      "circuits?demo=growth&mode=cascade&t=78072",
      "circuits?demo=growth&mode=quadpair&t=18504",
      "circuits?demo=growth&mode=quadops&t=4352",
      "circuits?demo=growth&mode=lasting&t=234",
      "circuits?demo=growth&mode=vault&t=1496",
      "circuits?demo=growth&mode=speednand&t=630",
      "circuits?demo=growth&mode=cues&t=4",
      "circuits?demo=growth&mode=journey&t=15900",
      "circuits?demo=growth&mode=sampler&t=108",
      "circuits?demo=growth&mode=dfa&t=15350",
      "circuits?demo=growth&mode=duetgates&t=3190",
      "circuits?demo=growth&mode=duetloop&flip=1&t=3310",
      "circuits?demo=growth&mode=duetwatch&t=16780",
      "circuits?demo=growth&mode=gatepair&word=6D&state=4&t=11489",
      "circuits?demo=growth&mode=writegate&flip=1&t=6221",
      "circuits?demo=growth&mode=write&word=120%2F10SI00SI&t=18438",
      "circuits?demo=growth&mode=scanner&t=29927",
      "circuits?demo=growth&mode=scanraw&flip=1&t=3587",
      "circuits?demo=growth&mode=junction&t=4145",
      "circuits?demo=growth&mode=eqcounter&t=4983",
      "circuits?demo=growth&mode=port&t=671",
      "circuits?demo=growth&mode=fourpass&word=101001010001&t=3510",
      "circuits?demo=growth&mode=twopass&t=1272",
      "circuits?demo=growth&mode=rate&t=390",
      "circuits?demo=growth&mode=rhythm&t=738",
      "circuits?demo=growth&mode=stagger&t=300",
      "circuits?demo=growth&mode=counted&t=684",
      "circuits?demo=growth&mode=counted&word=0%2F6%2F2&state=3&t=120",
      "circuits?demo=growth&mode=compass&t=2690",
      "circuits?demo=growth&mode=borrow&t=685",
      "circuits?demo=growth&mode=addressed&t=1918",
      "circuits?demo=growth&mode=far&t=330",
      "circuits?demo=growth&mode=quarter&t=120",
      "circuits?demo=growth&mode=distance&t=330",
      "circuits?demo=growth&mode=marked&t=117",
      "circuits?demo=growth&mode=outpost&t=274",
      "circuits?demo=growth&mode=returnline&t=248",
      "circuits?demo=growth&mode=bell110&t=78","circuits?demo=growth&mode=pulse110&t=96","circuits?demo=growth&mode=ring110&t=15",
      "circuits?demo=growth&mode=remotegate&t=275",
      "circuits?demo=growth&mode=unary&t=28",
      "circuits?demo=growth&mode=policy&word=6%2F8%2F12&t=4",
      "circuits?demo=growth&mode=handoff&t=205",
      "circuits?demo=growth&mode=counterflip&flip=1&t=157",
      "circuits?demo=growth&mode=dualread&t=5700",
      "circuits?demo=growth&mode=drive&t=5600",
      "circuits?demo=growth&mode=bankroute&t=6090",
      "circuits?demo=growth&mode=remote&t=544",
      "circuits?demo=growth&mode=quad&flip=1&t=1123",
      "circuits?demo=growth&mode=radial&t=0",
      "circuits?demo=growth&mode=pace&t=21",
      "circuits?demo=growth&mode=timed&t=339",
      "circuits?demo=growth&mode=contact&t=17968",
      "circuits?demo=growth&mode=switch&t=12",
      "circuits?demo=growth&mode=ripple&t=512",
      "circuits?demo=growth&mode=transit&t=1345",
      "circuits?demo=growth&mode=dyadic&t=1292",
      "circuits?demo=growth&mode=compose&t=60",
      "circuits?demo=growth&mode=compose&word=6%2F2%2FA&flip=1&state=3&t=100",
      "circuits?demo=growth&mode=outputs&t=268",
      "circuits?demo=growth&mode=travelpair&t=3807",
      "circuits?demo=growth&mode=frontnor&t=3893",
      "circuits?demo=growth&mode=reload&t=2900",
      "circuits?demo=growth&mode=tasks&t=6001",
      "circuits?demo=growth&mode=adder&t=23878",
      "circuits?demo=growth&mode=live&t=155",
      "circuits?demo=growth&mode=quick&flip=1&t=136",
      "circuits?demo=growth&mode=mini&t=140",
      "circuits?demo=growth&mode=watch&word=71A09&t=240",
      "circuits?demo=growth&mode=sensor&t=5228",
      "circuits?demo=growth&mode=echo&t=92",
      "circuits?demo=growth&mode=fresh&flip=1&t=281",
      "circuits?demo=growth&mode=retain&flip=1&t=620",
      "circuits?demo=growth&mode=append&word=1&t=5000",
      "circuits?demo=growth&mode=sweeps&t=491",
      "circuits?demo=growth&mode=wave&state=1&flip=1&t=73",
      "circuits?demo=growth&mode=tables&t=5604",
      "circuits?demo=storage&mode=banks&t=8192",
      "circuits?demo=storage&mode=address&state=53&flip=1&t=16384",
      "circuits?demo=storage&mode=tape&t=56",
      "circuits?demo=storage&mode=alarm&t=885",
      "circuits?demo=storage&mode=dot&t=53146",
      "circuits?demo=storage&mode=archive&t=68",
      "circuits?demo=storage&mode=sequence&t=6",
      "circuits?demo=storage&mode=store&word=11111%2F2&flip=1&t=8198",
      "circuits?demo=storage&mode=reread&word=4&state=1&t=18438",
      "circuits?demo=storage&mode=bank&word=10&flip=1&t=32",
      "circuits?demo=storage&mode=seven&word=01&t=6720",
      "circuits?demo=storage&mode=signed&word=-3&t=1152",
      "circuits?demo=storage&mode=actions&t=271666","simulator?t=316","simulator?op=B&t=3","simulator?computer=trits","simulator?computer=bobbin","simulator?computer=eight","simulator?computer=eight&run=latch","simulator?computer=universal","proof?lab=logic","proof?lab=alarm","proof?lab=strike","proof?lab=bank","proof?lab=join","proof?lab=fanout","circuits?demo=nand&t=8","circuits?demo=copies&t=215",
      "circuits?n=4&flip=3&t=230&strip=1","circuits?demo=loop&flip=1&t=10",
      "circuits?demo=moving&rounds=256&edit=Z255&t=1024","circuits?demo=moving&mode=program&code=00101101&t=8",
      "circuits?demo=packets&machine=trit&state=2&ops="+Array(12).fill("swap12").join(",")+"&t=2592",
      "circuits?demo=weighted&mode=counter&word="+"-".repeat(12)+"&t=5472",
      "circuits?demo=weighted&mode=probes&word="+"%2B".repeat(12)+"&t=15984",
      "circuits?demo=moving&mode=toffoli&bits=110&t=12","circuits?demo=moving&mode=three&bits=111&t=10",
      "circuits?demo=weighted&mode=square&word=%2B%2B--&t=19200",
      "circuits?demo=weighted&mode=phase&word=NAB&state=1&t=660",
      "circuits?demo=clocks&mode=zero&word=%2B%2B&t=3552",
      "circuits?demo=clocks&mode=latch&word=145620345123&t=1130",
      "circuits?demo=clocks&mode=four&word=2C%200C%203%201%202%200&t=1764",
      "circuits?demo=clocks&mode=memory&flip=1&t=2688",
      "circuits?demo=programs&mode=branch&word=XH&t=12360",
      "circuits?demo=programs&mode=selector&flip=1&t=286",
      "circuits?demo=programs&mode=lookup&state=7&t=551890",
      "circuits?demo=programs&mode=paired&state=24&t=4096",
      "circuits?demo=programs&mode=digits&word=16&t=6144",
      "circuits?demo=programs&mode=forward&flip=1&t=624",
      "circuits?demo=programs&mode=toffoli&word=E3&t=12288",
      "circuits?demo=programs&mode=tiles&t=6",
      "circuits?demo=wake&mode=bank&bits=1100101011100001&k=2&t=1102",
      "circuits?demo=wake&mode=right&bits=1101&k=1&flip=1&t=1115",
      "circuits?demo=weighted&mode=packets&state=2&word="+"PMNA".repeat(6)+"&t=5472","circuits?demo=growth&mode=fold2&t=957","circuits?demo=growth&mode=strip110&t=96","structures?term=relay","proof","proof?route=counters"];
    for (const width of [320,390,680,768,1024,1440]) {
      await page.setViewportSize({width,height:820});
      for(const hash of routes) {
        await page.goto(base+"#"+hash);
        // A resize can suspend animation frames before we reach the paint check.
        await page.waitForFunction(slug=>document.querySelector("nav [aria-current]")?.hash==="#"+slug,
          hash.split("?")[0],{polling:50});
        if(hash.includes("demo=growth")||hash.includes("demo=storage")||hash.includes("demo=weighted")||hash.includes("demo=clocks")||hash.includes("demo=programs")){
          const target=new URLSearchParams(hash.split("?")[1]).get("t");
          await page.waitForFunction(t=>document.querySelector("#tick")?.textContent===t,target,{polling:50});
        }
        await page.evaluate(()=>document.fonts.ready);
        // A viewport resize can stall the headless compositor. Force a paint
        // if it goes idle, then require both frames before measuring overflow.
        const painted=await page.evaluate(()=>new Promise(resolve=>{
          window.testPainted=false;
          const timer=setTimeout(()=>resolve(false),1000);
          requestAnimationFrame(()=>requestAnimationFrame(()=>{
            clearTimeout(timer);window.testPainted=true;resolve(true);
          }));
        }));
        if(!painted){
          await page.screenshot({clip:{x:0,y:0,width:1,height:1},timeout:5000});
          await page.waitForFunction(()=>window.testPainted,null,{polling:50});
        }
        const spill=await page.evaluate(()=>[...document.querySelectorAll("body,nav,.topbar .wrap,.samples,.sampled,.sites,.monitor,.bar,.workspace,.controls,.opcodes,.bench,.card,.plot-tools,.now-panel,.out-panel,.lesson,.actions,.structure-lab,.finder-tools,.structure-filter,.structure-search,.structure-work,.structure-key,.circuit-host,.moving-action,.moving-step,.packet-sample,.packet-matrix,.w-status,.w-now,.w-grid,.w-location,.w-pair,.w-probe,#weighted-readout,#w-letters,#c-events,.c-ops,#c-form,#c-lessons,#c-value,.lookup-table,.finder-picks,.store-table,.revisit-list,.scan-grid,.scan-row,.g-board,.catalog,.gate-bank,.clock-grid,.count-grid,.circuit-index,.proof-index,.wave-board,.wave-strip,.wave-watch,.strip-board,.strip-rows,.proof-results,.proof-topic,.proof-route")].filter(el=>el.scrollWidth>el.clientWidth+1).map(el=>[el.className,el.scrollWidth-el.clientWidth]));
        if(hash.includes("demo=growth")||hash.includes("demo=storage")){
          const space=await page.evaluate(()=>document.querySelector(".time").getBoundingClientRect().left-document.querySelector(".seek").getBoundingClientRect().right);
          assert(space>=0,width+" "+hash+" scrubber and timestamp overlap");
        }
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
    console.log("Chromium passed all 64 gate cases, playback, keyboard, editing, shared URLs, unified circuit navigation, moving registers, packets, weighted counters, phase NAND, rolling memory, control clocks, sixteen program modes, readback and growing-memory circuits, ranked Lean results and six viewport widths at "+base);
  } finally {
    await browser.close();
    server?.close();
    if(errors.length)console.error(errors);
  }
}
module.exports={serve};
if(require.main===module)run().catch(err=>{console.error(err);process.exit(1)});
