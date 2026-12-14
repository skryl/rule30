import {compose} from "./compose.mjs";
import {travel} from "./travel.mjs";
import {accumulator,reload} from "./commands.mjs";
import {periodic,choice} from "./quick.mjs";
import {front,live,twin} from "./routes.mjs";
import {target} from "./target.mjs";

export const controllerModes={
  compose:["Two linked gates","6/2/A","G/H/input",4,3],
  outputs:["Two outputs","6/8","G/H",4,3],
  travelpair:["Two moving registers","NNNNNN","Commands",4,3],
  frontnor:["Traveling NOR","00101","Bits",4,3],
  recall:["After a clear","8","Hex gate",4,3],
  reload:["Read and reuse","6","Hex gate",8,7],
  tasks:["Mix loads and writes","610/1/?/811/?","Steps",0],
  storecmd:["NAND and test","111?01","Steps",0],
  select:["Pass count","5","Hex gate",4,0],
  quick:["8-tick clock","4CB3F1163","Hex word",0],
  gate8:["Gate into NAND","6","Hex gate",8,5],
  chain8:["Two NANDs","101","ABC",0],
  beacon:["Choose a station","6","Hex gate",4,2],
  schedule:["Plan eight reads","11001101","Decisions",0],
  adder:["Delayed half adder","11","AB",0],
  front:["Traveling gate","10","XY",2,0],
  live:["All 256 maps","2330/2330/2330","Tables",4,0],
  twin:["Two visits per gate","11/10/00/01","Pairs",4,3],
  target:["Stored targets","10110110","Pairs",2,1],
  supply:["Repeat targets","111010","Pairs",2,1],
  mini:["28-tick write","10110110","Pairs",2,1],
};
export const controllerBuilders={
  compose,outputs:compose,travelpair:travel,frontnor:travel,
  recall:accumulator,reload,tasks:reload,storecmd:accumulator,select:accumulator,
  quick:periodic,gate8:periodic,chain8:periodic,beacon:choice,
  front,live,twin,target,supply:target,mini:target
};
export const controllerEdits=["compose","outputs","recall","quick","live","twin","target","supply","mini"];
