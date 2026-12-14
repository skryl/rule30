// Record real browser frames at every tick. The virtual clock keeps the
// recording cadence stable even when encoding video is slower than playback.
const { chromium } = require("playwright");
const { spawn } = require("node:child_process");
const { once } = require("node:events");
const assert = require("node:assert/strict");
const fs = require("node:fs");

async function capture() {
  const browser = await chromium.launch({executablePath:process.env.CHROMIUM_PATH ||
    (fs.existsSync("/usr/bin/chromium") ? "/usr/bin/chromium" : undefined)});
  const page = await browser.newPage({viewport:{width:1280,height:900},reducedMotion:"reduce"});
  const pipe = spawn("ffmpeg",["-hide_banner","-loglevel","warning","-y",
    "-f","image2pipe","-framerate","11","-vcodec","png","-i","pipe:0",
    "-vf","format=yuv420p","-c:v","libx264","-crf","15","-preset","slow",
    "-movflags","+faststart","docs/rule30-demo.mp4"],{stdio:["pipe","inherit","inherit"]});
  const closed = once(pipe,"close");
  try {
    await page.clock.install({time:new Date("2026-01-01T00:00:00Z")});
    await page.clock.pauseAt(new Date("2026-01-01T00:00:05Z"));
    await page.goto(process.argv[2]||"http://localhost:3000/",{waitUntil:"networkidle"});
    await page.evaluate(()=>document.fonts.ready);
    const h = await page.locator(".bench").evaluate(el=>2*Math.ceil((el.getBoundingClientRect().bottom+14)/2));
    const clip={x:0,y:0,width:1280,height:h};
    const frame=async (copies=1)=>{
      const pixels=await page.screenshot({clip});
      for(let i=0;i<copies;i++) if(!pipe.stdin.write(pixels))await once(pipe.stdin,"drain");
    };
    await frame(12);
    await page.locator(".play").click();
    for(let t=1;t<=316;t++) {
      await page.clock.fastForward(91);
      assert.equal(await page.textContent("#tick"),String(t));
      await frame(t===316?28:1);
    }
    assert.equal(await page.textContent("#letters"),"RULE 30");
    console.log("Captured the program from tick 0 to tick 316 at 11 fps.");
  } finally {
    pipe.stdin.end();
    await browser.close();
    const [code]=await closed;
    assert.equal(code,0);
  }
}
capture().catch(err=>{console.error(err);process.exit(1);});
