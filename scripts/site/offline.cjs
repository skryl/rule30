// Rebuild the one-file simulator with Node and esbuild. Run from the repo root.
const fs=require("node:fs");
const path=require("node:path");
const {buildSync}=require("esbuild");
const {execFileSync}=require("node:child_process");
const folder=path.resolve(__dirname,"../../docs");
const web="https://rule30.computer/";
const read=(name,format="utf8")=>fs.readFileSync(path.join(folder,name),format);
const embed=(name,type)=>`data:${type};base64,${read(name,"base64")}`;
const specs=Object.fromEntries(fs.readdirSync(folder).filter(n=>n.endsWith(".json"))
  .map(n=>[n.slice(0,-5),JSON.parse(read(n))]));
const app=read("app.mjs")
  .replace(/async function table\(name\) \{[^}]+\}/,()=>`const specs=${JSON.stringify(specs)};
async function table(name){return specs[name];}`)
  .replace('location.href.split("#")[0]+hash',`"${web}"+hash`);
if(app.includes("import.meta.url")||app.includes("fetch("))throw Error("Unbundled network request");
const js=buildSync({
  stdin:{contents:app,resolveDir:folder,loader:"js",sourcefile:"app.mjs"},
  format:"iife",target:"es2023",minify:true,bundle:true,write:false,
}).outputFiles[0].text.replace(/<\/script/gi,"<\\/script");
const css=name=>read(name).replace(/url\(\.\/(fonts\/[\w-]+\.woff2)\)/g,
  (_,file)=>"url("+embed(file,"font/woff2")+")");
const licenses=fs.readdirSync(path.join(folder,"fonts")).filter(f=>f.endsWith("-OFL.txt"))
  .map(f=>read("fonts/"+f)).join("\n").replaceAll("&","&amp;").replaceAll("<","&lt;");
const html=read("index.html")
  .replace(/^\s*<link rel="preload"[^>]+>/gm,"")
  .replaceAll("./mark.svg",embed("mark.svg","image/svg+xml"))
  .replace(/<link rel="stylesheet" href="\.\/(.+?\.css)">/g,(_,name)=>"<style>"+css(name)+"</style>")
  .replace('<script type="module" src="./app.mjs"></script>',()=>`<script type="module">${js}</script>`)
  .replace(/<a [^>]*href="\.\/rule30-lab.zip"[^>]*>.*?<\/a>/g,'<span>Offline edition</span>')
  .replaceAll('href="./','href="'+web)
  .replace('</body>',()=>`<template id="font-licenses">${licenses}</template>\n</body>`);
if(process.argv[2])fs.writeFileSync(process.argv[2],html);
else {
  const archive=path.join(folder,"rule30-lab.zip");
  // Keep the previous download usable until the complete ZIP exists.
  // A large synchronous stdin transfer can stall on a full pipe.
  const work=fs.mkdtempSync(path.join(folder,".offline-"));
  try {
    const source=path.join(work,"rule30-lab.html");
    const next=path.join(work,"rule30-lab.zip");
    fs.writeFileSync(source,html);
    execFileSync("python3",["-c",[
      "import pathlib,sys,zipfile",
      "with zipfile.ZipFile(sys.argv[1],'w') as z:",
      "    f=zipfile.ZipInfo('rule30-lab.html')",
      "    f.external_attr=0o100644<<16",
      "    z.writestr(f,pathlib.Path(sys.argv[2]).read_bytes(),compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)",
    ].join("\n"),next,source],{stdio:"inherit"});
    fs.renameSync(next,archive);
  } finally {
    fs.rmSync(work,{recursive:true,force:true});
  }
  console.log("Wrote "+archive);
}
