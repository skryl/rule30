import {binary} from "./kernel-binary.mjs";
let compiled;
try {
  compiled=new WebAssembly.Module(Uint8Array.from(atob(binary),c=>c.charCodeAt(0)));
} catch {
  // Older browsers can use the equivalent JS update and inverse.
}
export const accelerated=Boolean(compiled);
const base=131072;
function instance(bytes) {
  const {exports}=new WebAssembly.Instance(compiled);
  const missing=base+bytes-exports.memory.buffer.byteLength;
  if(missing>0)exports.memory.grow(Math.ceil(missing/65536));
  return exports;
}
export function packedBuffer(n) {
  const kernel=compiled?instance(4*n+64):null;
  const data=kernel?new Uint32Array(kernel.memory.buffer,base+16,n):new Uint32Array(n);
  return {data,kernel};
}
let inverse;
export function inverseScan(bytes,ticks,drive,undo) {
  const {memory,undo:scan}=instance(33152+bytes.length);
  if(!inverse) {
    inverse=Uint16Array.from({length:16384},(_,k)=>{
      let x=k&255, y=0;
      for(let t=0;t<3;t++){
        x=undo[(((k>>>(8+2*t))&3)<<8)|x];
        y|=(x&3)<<(8+2*t);
      }
      return y|x;
    });
  }
  new Uint16Array(memory.buffer,base,16384).set(inverse);
  new Uint8Array(memory.buffer,base+32768,384).set(drive);
  const data=new Uint8Array(memory.buffer,base+33152,bytes.length);
  data.set(bytes);
  scan(data.byteOffset,bytes.length,ticks,base,base+32768);
  bytes.set(data);
}


// target is the terminal row sampled from site 0 toward the west.
// Unlike inverseScan, this restores a stationary two-site receiver.
export function stationaryInverse(drive,target,width) {
  if(!compiled){
    let a=BigInt("0b"+[...drive].reverse().join("")),b=0n;
    const high=1n<<BigInt(drive.length),mask=high-1n,out=new Array(width);
    for(let i=0;i<width;i++){
      if(target[i%target.length]==="1")a|=high;
      out[width-i-1]=Number(a&1n);
      const left=((a>>1n)^(a|b))&mask;
      b=a;a=left;
    }
    return out.join("");
  }
  const words=Math.ceil((drive.length+1)/128)*4+4;
  const {memory,west}=instance(8*words+target.length+width);
  const a=new Uint32Array(memory.buffer,base,words);
  const terminal=new Uint8Array(memory.buffer,base+8*words,target.length);
  const output=new Uint8Array(memory.buffer,terminal.byteOffset+target.length,width);
  for(let i=0;i<drive.length;i++)if(drive[i]==="1")a[i>>>5]|=1<<(i&31);
  for(let i=0;i<target.length;i++)terminal[i]=Number(target[i]);
  west(base,base+4*words,drive.length,terminal.byteOffset,target.length,output.byteOffset,width);
  return new TextDecoder().decode(output);
}
