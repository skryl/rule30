// Run with make book-browser. The PDF checker supplies the actual link targets
// and page numbers so an edited book needs no second, hand-maintained list.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const {chromium} = require("playwright");
const {serve} = require("./site_browser.cjs");

async function check(page, fragment) {
  const [section, query] = fragment.split("?");
  const params = Object.fromEntries(new URLSearchParams(query));
  const selector = {
    simulator: "#computer", instructions: ".hex-code", structures: "#structure-name",
    proof: ".proof-route", circuits: "#circuit-items",
  }[section];
  assert(selector, "Unknown section " + section);

  // Wait for the new route even when both examples use the same controls.
  await page.evaluate(hash => new Promise(resolve => {
    if (location.hash === "#" + hash) return resolve();
    window.addEventListener("hashchange", () => resolve(), {once: true});
    location.hash = hash;
  }), fragment);
  // Returning a boolean lets Chromium release each previous simulation.
  await page.waitForFunction(s => !!document.querySelector(s + ", main [role=alert].intro"),
    selector, {polling: 50});

  const result = await page.evaluate(() => {
    const get = s => document.querySelector(s);
    const value = s => get(s)?.value;
    const text = s => get(s)?.textContent;
    return {
      error: text("main [role=alert].intro"),
      computer: value("#computer"), op: text(".hex-code"), t: text("#tick"),
      run: value("#bb-choice"), k: value("#tag-number"), example: value("#cm-example"),
      pop: value("#pop-number"), mode: value("#c-mode"), machine: value("#packet-machine"),
      state: value("#c-state"), word: value("#c-word"),
      term: get("[data-term][aria-pressed=true]")?.dataset.term,
      studies: {"current-row": !!get("#cr-test"), feedback: !!get("#ff-cmd"), transfer: !!get("[data-cf-select]")},
      routes: Array.from(document.querySelectorAll(".proof-route"), el => el.dataset.route),
      weighted: !!get("#weighted-mode"),
    };
  });
  assert(!result.error, result.error);
  if (section === "simulator") params.computer ??= "simple";
  if (section === "instructions") params.op ??= "7";
  if (params.view === "reader") params.run = "reader-" + params.run;
  if (params.study) assert(result.studies[params.study], "Expected study " + params.study);
  if (params.route) assert(result.routes.includes(params.route), "Unknown approach " + params.route);
  if (params.demo === "weighted") assert(result.weighted, "Missing weighted register");
  for (const field of ["computer", "op", "t", "run", "k", "example", "pop", "machine", "mode", "word", "state", "term"]) {
    if (params[field] !== undefined) assert.equal(result[field], params[field], field);
  }
}

async function run(links) {
  assert(Object.keys(links).length, "The PDF contains no laboratory links");
  const server = serve();
  let browser;
  try {
    await new Promise(resolve => server.listen(0, "127.0.0.1", resolve));
    const executablePath = process.env.CHROMIUM_PATH || (fs.existsSync("/usr/bin/chromium") ? "/usr/bin/chromium" : undefined);
    browser = await chromium.launch({executablePath});
    const page = await browser.newPage({reducedMotion: "reduce"});
    const errors = [];
    page.setDefaultTimeout(30000);
    page.on("pageerror", error => errors.push(error.message));
    page.on("console", message => { if (message.type() === "error") errors.push(message.text()); });
    page.on("response", res => { if (!res.ok()) errors.push(res.status() + " " + res.url()); });
    await page.goto("http://127.0.0.1:" + server.address().port + "/rule30/");
    for (const [hash, pages] of Object.entries(links)) {
      try {
        await check(page, hash);
        assert.deepEqual(errors, []);
      } catch (error) {
        console.error("Check PDF pages " + pages.join(", ") + " at #" + hash);
        for (const message of errors) console.error(message);
        console.error(await page.evaluate(() => [location.hash, document.querySelector("main")?.innerText.slice(0, 100)]));
        throw error;
      }
    }
    console.log("Chromium verified " + Object.keys(links).length + " interactive links from the PDF");
  } finally {
    await browser?.close();
    server.close();
  }
}

run(JSON.parse(fs.readFileSync(0, "utf8"))).catch(error => { console.error(error); process.exitCode = 1; });
