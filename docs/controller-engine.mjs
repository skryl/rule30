import * as send from "./send-runs.mjs";
import {ruleScan,strip110,ring110,wave110} from "./rule110.mjs";
import {tagRun,fourRun} from "./four-station.mjs";
import {pollRun,linkRun,rivetRun} from "./field.mjs";
import {meterRun} from "./meter.mjs";
import {recallRun} from "./recall85.mjs";
import {voteRun} from "./vote.mjs";
import {cadenceRun} from "./cadence.mjs";
import {repetitionRun} from "./repetition.mjs";
import {pairfeedRun} from "./pairfeed.mjs";
import {forgeRun} from "./forge.mjs";
import {tripwireRun} from "./tripwire.mjs";
import {wheelRun} from "./wheel.mjs";
import {hollyRun} from "./holly.mjs";
import {loopback,triplet} from "./loopback.mjs";
import {reelClock} from "./reel.mjs";
import {returnClock} from "./halt-return.mjs";
import {flagClock} from "./halt-flag.mjs";
import {directClock} from "./halt-direct.mjs";
import {portClock} from "./halt-port.mjs";
import {freeClock,triggerClock,retriedClock} from "./halt-free.mjs";
import {pocket} from "./halt-pocket.mjs";
import {stopClock} from "./halt-stop.mjs";
import {spruce} from "./halt-transfer.mjs";
import {islands} from "./halt-islands.mjs";
import {quad} from "./quad.mjs";
import {repeat} from "./repeat.mjs";
import {cues,sampler,trip,phase} from "./taps.mjs";
import {duet} from "./duet.mjs";
import {writes} from "./write.mjs";
import {stationary} from "./stationary.mjs";
import {subtract} from "./subtract.mjs";
import {slowdown} from "./counter-time.mjs";
import {junction,port} from "./junction.mjs";
import {bearing} from "./bearing.mjs";
import {borrow,options} from "./written.mjs";
import {distance,crossing} from "./countdown.mjs";
import {marked,outpost} from "./tagged.mjs";
import {counted} from "./counted.mjs";
import {pace,timed,transit} from "./dispatch-time.mjs";
import {station,radial} from "./station.mjs";
import {switches,contact,ripple,dyadic} from "./returning.mjs";
import {decoder,bankRead} from "./readback.mjs";
import {counter} from "./unary.mjs";
import {compose} from "./compose.mjs";
import {travel} from "./travel.mjs";
import {accumulator,reload} from "./commands.mjs";
import {periodic,choice} from "./quick.mjs";
import {front,live,twin} from "./routes.mjs";
import {target} from "./target.mjs";
import {writeback} from "./writeback.mjs";
import {balances,renew} from "./balances.mjs";
import {listen} from "./listener.mjs";
import {gray} from "./gray.mjs";
import {threegate} from "./return-gate.mjs";
import {tagqueue} from "./tag-queue.mjs";
import {bell} from "./bell.mjs";
import {siren,stopcell} from "./stop-signals.mjs";
import {canal,rearm,queueNor,growth,glimpse} from "./halt-lines.mjs";
import {priority,copy,approach,collide,selected} from "./halt-live.mjs";
import {register} from "./halt-register.mjs";
import {compare,splitHead,direct,replaceHead,syncHead} from "./halt-canals.mjs";
import {dock,beat,gap,octo,quint,railMemory} from "./halt-contacts.mjs";
import {growing,retry,lane,generations,remoteHead,fastest,drum,liveSwitch,twist,torch} from "./halt-receivers.mjs";
import {reader,alias} from "./halt-reader.mjs";
import {panel} from "./halt-panels.mjs";
import {restored,productive,duetWord,mast,runway,fork,acorn,well,selectNext,diagonal} from "./halt-trials.mjs";
import {sparse} from "./halt-packets.mjs";
import {queueTwin,queueSwitch,shutter,bellRelay,batch} from "./halt-lab.mjs";
import {sentry,sieve,aperture,bellStation} from "./halt.mjs";
import {qcontact} from "./queue-contact.mjs";
import {tagmark} from "./tag-mark.mjs";
import {tide} from "./tide.mjs";
import {walk} from "./walk.mjs";
import {slots} from "./slots.mjs";
import {equity} from "./equity.mjs";
import {sweepReturn} from "./sweep-return.mjs";
import {deck} from "./deck.mjs";
import {rayread,ribbon,shuttle} from "./observe.mjs";
import {arrival,mixer} from "./mixer.mjs";
import {fourkey,carryscan,walltest} from "./four.mjs";
import {twowrites,routed,glider,seam,duplex} from "./record.mjs";

export const controllerModes={
  drain:["Retry after the tag queue empties","010","Tape / edit",0],
  repeater:["Resend until the clock listens","D/101","Tape / gate",0],
  flaglink:["Follow a generated 0110 to the alarm","1","Bit / edit",0],
  miss2:["Catch a third arrival","1","Input / edit",0],
  dyad:["Hear two regenerated queue bits","00","Pair / edit",0],
  bitqueue:["Rotate four cyclic tag records","0110","Records",0],
  nandpair:["Chain two NAND operations","0011","Four bits",0],
  stopcell:["Listen at one cell","0","Site 183",0],
  siren:["A reserved halt flag","0110","Output",0],
  bell:["One tick to mark a halt","1","Tape",0],
  qpriority:["Which head wins?","3/001","Relays / tape",0],
  qcommon:["Change a live head","3/001","Relays / tape",0],
  qcopy:["What caused the report?","100","Queue tape",0],
  bdot:["A one-cell delay","3/0","Distance / bit",0],
  bedge:["A travelling disturbance","8","Periods",0],
  bcollide:["Two signals collide","0/11","Distance / bits",0],
  bcut:["Close the gate for XOR","0/11","Distance / bits",0],
  qsum:["A queue half adder","11/ssss","Bits / program",0],
  qthree:["Three queue taps","010/ssssss","Bits / program",0],
  bglimpse:["See the head at the alarm","17/2/1011010","Site / visit / tape",0],
  bselect:["Reuse the collision bit","0/xor/10","Delay / test / bits",0],
  bpair:["Compute on two live cells","0/6/2/01","Delay / gate / site / bits",0],
  qcompare:["Compare by position","eq/3/3","Test / m / n",0],
  qsplit:["Split, two defects","1/0/1","Height / m / n",0],
  qpace:["13 ticks per command","1/0/1","Height / m / n",0],
  qdirect:["First append, then read","0/11","Relays / tape",0],
  qchild:["Is the head present?","0/1","Relays / bit",0],
  qswap:["Replace a generated bit","1","One bit or empty",0],
  qsync:["Time the first success","5000/1","Edit tick / bit",0],
  qecho:["A generated queue tap","100","Tape",0],
  qdock:["Read two queue taps","01","Two letters",0],
  qbeat:["One tick per command","1/1","Bound / mask",0],
  qgap:["Close a receiver","5/0001001","Cutoff / pins",0],
  bocto:["Program three bits","9/110/e8","Span / abc / hex",0],
  bquint:["Change the fifth outcome","24/010/10","Span / abz / hex",0],
  rrail:["Keep a moving bit","0/4","Bit / sample",0],
  qgrow:["Silent growing queues","10","Two-bit tape",0],
  qlane:["63,823 stations","10","Queue tape",0],
  qretry:["Retry a marked slot","2/01","Distance / tape",0],
  qseed:["Two generations at one alarm","10","Queue tape",0],
  qspan:["A remote queue signal","4/11","Distance / tape",0],
  qfront:["Race the fastest packet","0/5","Phase / stations",0],
  rdrum:["Wait through missed trials","4/1","Misses / bit",0],
  rlive:["Rewrite a NAND switch","1/2","Bit / round",0],
  btwist:["A regenerated register","IX","Operations",0],
  btorch:["Count autonomous commands","101/2/4","Bits / K / gate",0],
  qendless:["A four-cell program change","10","Tape / edit",0],
  qrestore:["Two changes bring the signal back","10/11","Tape / flips",0],
  qbinary:["Hear a mark on the third visit","0001","Tape / edit",0],
  qfour:["Try the marked slot twice","01","Tape / edit",0],
  qtrigger:["Trace a generated mark","1","Tape / edit",0],
  qfree:["Wait for a live operand","LATE","Bits or LIVE / trial",0],
  qchord:["Pick a first break","67/66","Board / choice or misses",0],
  qport:["Wait without a deadline","2/1","Block / bit or quiet trials",0],
  qflag:["Write 0110 and break the clock","0110","Four bits",0],
  qreturn:["Relay a packet back to site 0","3","Hops or BUILD",0],
  reel:["Read a queue at a fixed head","10110","Bits",0],
  loopback:["Rewrite a queue at site 22","01","Tape / pin",0],
  forge:["Return pairs to one of two heads","01010","Input bits",0],
  tripwire:["Drive a queue from a moving sender","100","Bits / relay",0],
  wheel:["Read a fresh write two turns later","10","Bits / edit",0],
  holly:["Run six rules with a missing beat","101","Input tape",0],
  ring110:["Repeat a four-cell Rule 110 ring","0001","Ring / flip",0],
  pulse110:["Enable a Rule 110 gate by command","000001000000","Enable bits",0],
  bell110:["Generate a clock break on the orbit","111","Phase / flip",0],
  strip110:["Repeat three Rule 110 cells", "001", "Three bits", 0],
  scan110:["Scan one Rule 110 row", "1001110100110101", "Input / edges", 0],
  fold110:["Read Rule 110 from the center out", "1001110100110101", "Input / edges", 0],
  twice110:["Compute two Rule 110 generations", "1001110100110101", "Input / trial", 0],
  fold2:["Read two full Rule 110 rows", "1001110100110101", "Input / edges", 0],
  atlas110:["Align two Rule 110 answers", "0111", "Neighbors / trial", 0],
  fourtag:["Run a returning cyclic tag tape", "10", "Tape / trial", 0],
  station4:["Watch a written bit reach the head", "0100", "Queue / control", 0],
  taglink:["Send a generated halt to a distant clock", "111", "Tape / trial", 0],
  poll:["Vote by flipping bare clock cells", "110", "Toggle masks", 0],
  rivet:["Test fresh eastern data on every lap", "loud", "Word / trial", 0],
  scanmeter:["Drive a clock from a generated tape","01","Input / trial",0],
  thirteen:["Report the exact empty command","1","Sender / trial",0],
  meter:["Write a stop bit into a live queue","101","Input / trial",0],
  recall85:["Return stored data to a writer","0","Bit / next / trial",0],
  plane:["Load four bits on one fixed board","0000","Input tape",0],
  vote:["Protect a changing bit from repeated errors","1/XHH/100","Bit / code / errors",0],
  cadence:["Let one clock select two head sites","0101","Input tape",0],
  exchange:["Pass a stop packet between queues","100","Bits / packet",0],
  repetition:["Correct one damaged signal copy","111","Copies / links",0],
  pairfeed:["Keep two generated pairs together","11","Switches A B",0],
  triplet:["Write behind a third bit at site 23","010","Tape / pin",0],
  qduo:["Stop after consuming a zero","1","Tape / edit",0],
  qneedle:["Wait for a generated one","10","Tape / edit",0],
  qpocket:["Stop on an empty queue","10","Two input bits",0],
  qstop:["Break the clock permanently","0110","Flags / edit index",0],
  qmatch:["Compare two strings over many generations","111/101","Left / right / depth",0],
  qislands:["Read every test from one cell","11001100","Binary tape",0],
  qspruce:["Feed a second queue from a generated bit","1","Bit / contact",0],
  qreader:["Watch the one-counter reader","1","Append 0 or 1",0],
  qalias:["When the halt pattern lies","10","01 or 10",0],
  qpanel:["Two zeros at one fixed cell","10","Tape / trial",0],
  qcut:["One cell for each possible date","01110","Bits / trial",0],
  qgrove:["Rewrite every flag before testing","0001","Flags / trial",0],
  qduet:["Two reports in one window","11/3","Tape / edit",0],
  qmast:["A mark stored forever","G/01","Program / tape",0],
  qrunway:["A grandchild triggers a fixed alarm","10/4","Tape / edit",0],
  qcanopy:["Four triggers, one two-cell alarm","10/4","Tape / edit",0],
  qfork:["When an alarm bypasses its head","11","Tape / edit",0],
  racorn:["Remember the previous sample","00","Two samples",0],
  bwell:["A generated head on every visit","X/0","Table / bit",0],
  bchain2:["Two consecutive lookups","1011/01/10","Bits / tables",0],
  rpair:["Two moving columns at their limit","0","Row 0 or 1",0],
  qcanal:["A packet through relays","3/1","Relays / tape",0],
  qnor:["Two cells accept a head","100110101","Queue tape",0],
  qrearm:["A clock can fire too often","1","Tape",0],
  bgrow:["A growing queue","2/101101001","Rate / tape",0],
  sparse:["A 14-phase tag alarm","01","Binary tape",0],
  qtwin:["Two independent source bits","2/10","Writes / bits",0],
  brelay:["Which generated head?","01101","Free bits",0],
  qswitch:["Reverse a queue report","1011010","Tape",0],
  batch:["Compare a list of records","101/11 1111/0000","Records",0],
  shutter:["Two counts at one cell","5/6","Two levels",0],
  qcycle:["A productive silent loop","1","Tape",0],
  qfirst:["The first generated mark","10","Tape",0],
  bstation:["Command detection at a fixed pair","1","Tape",0],
  qsieve:["A recurring receiver","1","Tape",0],
  aperture:["A timed second pass","0010","Bits",0],
  qcontact:["A stationary queue alarm","0","Tape",0],
  tagqueue:["Cyclic tag observer","1","Tape",3,0],
  tagmark:["Is this the halt signal?","001","Tape",0],
  tide:["A remote shortening","1/1101","Index / tail",2,0],
  walk:["Walk through every pair","0","Block",0],
  slots:["First free slot","0","Reservations",0],
  reclaim:["Free and reuse","1","Reservations",0],
  threegate:["Gate every 14 ticks","101/256","RST / distance",2,0],
  equity:["Read both amounts again","1/0","U/V",2,0],
  sweepread:["A write decides a scan","1/2","X/Y",0],
  tritloop:["Transfer a ternary digit","0/2","X/Y",0],
  renew:["Keep both balances","129/130","U/V",2,0],
  balances:["Two comparisons","3/2/6/5","A/B/U/V",4,0],
  gray:["A write chooses a digit","0/0","X/Y",0],
  deck:["Read both records","10/111/01","Pairs and tests",2,0],
  listen:["One cell reads a word","10101100","Digits",2,0],
  writeback:["Read the new bit","10","A B",2,0],
  twowrites:["Two alternating writes","1000","A Y Z W",0],
  routed:["Computed destination","11/01","AB / YZ",0],
  glider:["A pulse on a tape","11/1010","AB / tape",0],
  seam:["A neighboring write","11/010100","AB / triples",0],
  duplex:["Up or down","-3","Initial count",2,1],
  fourkey:["Four-bit programs","4111","Hex key",16,8],
  carryscan:["Read, write, return","3","Digit",0],
  walltest:["A fixed counter test","8","Initial Y",0],
  shuttle:["A stored decision","0010","P Q A B",0],
  rayread:["Two deep reads","1/3","Visit pair",2,0],
  ribbon:["Remote Toffoli","111/10","CAB/memory",0],
  mxprogram:["Sample, emit, clear","SECESE/110","Code/input",0],
  mxloop:["Latch a sample","110","A B C",0],
  mxalarm:["Delay the alarm","29","First slot",0],
  cascade:["Four stored returns","11","Inputs",0],
  quadpair:["Gates on two records","11","Inputs",0],
  quadrecall:["Recall after reset","1","Input",0],
  quadlag:["40 record locations","39","Index",0],
  quadops:["Eight cyclic instructions","01234567/19","Program/data",2,1],
  vault:["Reset and recover","01","Commands",2,0],
  speednand:["NAND by speed","51","Commands",2,1],
  sampler:["Sample NOR forever","110","Inputs",0],
  cues:["Wait for NAND","11","Inputs",0],
  journey:["Send a bit home","0I/1S","Trips",2,1],
  lasting:["One lasting bit","24","Samples",2,0],
  dfa:["Find a pattern","00101","Word",4,0],
  duetgates:["Write two bits at once","86/3A/76","Gate pairs",4,3],
  duetloop:["Reuse both bits forever","3A","Gate pairs",4,2],
  duetwatch:["Return a bit to the detector","3A","Gate pair",4,2],
  gatepair:["Two gates at one site","77","G then F",8,7],
  writegate:["Write inputs, read a gate","7","Hex gate",4,3],
  write:["Program four commands","17/11SI","Word/ops",0],
  scanner:["Choose twelve outputs","010101010101","Target bits",0],
  scanraw:["One bit changes a read","0/3","Input/passes",0],
  fourpass:["Subtract four times","000011","Digits",0],
  twopass:["Subtract twice","000001","Digits",0],
  rate:["AND selects a speed","10/1?","N/ops",4,1],
  rhythm:["Change the next delay","13","Blocks",4,1],
  stagger:["Choose a later digit","8","N/ops",8,6],
  junction:["Compare distances","1/1","k/n",0],
  eqcounter:["Equality starts a counter","1/1/00101","k/n/ops",0],
  port:["XOR starts a counter","3/00101","Count/ops",2,1],
  compass:["Read after reset","12/1101","Count/ops",0],
  borrow:["Binary subtraction","101000","Digits",2,1],
  addressed:["Addressed write","111","Choices",2,0],
  far:["Count into NAND","8/8/6","D/R/gate",4,2],
  quarter:["Addition with carry","8/8/C","D/R/gate",4,3],
  distance:["Count down to zero","12/9B","N/data",0],
  marked:["Two marked gates","6/2/A","G/H/input",4,3],
  outpost:["NAND outside the register","274","Flip tick",8,5],
  remotegate:["Return OR or NOT","NOT","Gate",4,2],
  returnline:["Leave and return","168","Flip tick",2,1],
  counted:["Two routes, one register","2/6/2","N/G/accept",8,7],
  remote:["Two distant records","510","Flip site",4,0],
  quad:["A fresh AND input","35","Flip tick",0],
  radial:["Moving NOR selector","5","Visits",16,14],
  pace:["NAND sets the clock","6/E","G/H",4,1],
  timed:["One scheduled report","39","Round",8,6],
  transit:["All nine-bit words","110101001","Find",0],
  switch:["Redirect later writes","3000/3110/3001/3111","Records",2,1],
  contact:["Two distant writes","011","XHD",0],
  ripple:["Three-bit cycle","8","Returns",8,7],
  dyadic:["Linked target bits","0","Launch",0],
  unary:["Growing count","3","Start",0],
  policy:["Choose +1 or −1","6/8/3","G/H/start",4,2],
  handoff:["Count into NAND","6/8","G/H",4,2],
  counterflip:["Separate alarm","6","Hex gate",4,0],
  dualread:["Use two results","8","Hex gate",4,1],
  third:["Use a third bit","6","Hex gate",8,5],
  drive:["Two live inputs","Q","Flip Q or R",4,2],
  bankroute:["Recover the selector","5","Delay",4,3],
  bankpoll:["Test two stored bits","8","Hex gate",4,1],
  bankflip:["Change one selected bit","5","Delay",0],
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
  drain:send.portRun,repeater:send.retryRun,flaglink:send.linkRun,miss2:send.portRun,dyad:send.dyadRun,bitqueue:send.bankRun,nandpair:send.bankRun,
  ring110,pulse110:wave110,bell110:wave110,strip110,scan110:ruleScan,fold110:ruleScan,twice110:ruleScan,fold2:ruleScan,atlas110:ruleScan,
  qpriority:priority,qcommon:priority,qcopy:copy,bdot:approach,bedge:approach,bcollide:collide,bcut:collide,
  qsum:register,qthree:register,bglimpse:glimpse,bselect:selected,bpair:selected,
  qcompare:compare,qsplit:splitHead,qpace:splitHead,qdirect:direct,qchild:direct,qswap:replaceHead,qsync:syncHead,
  qecho:dock,qdock:dock,qbeat:beat,qgap:gap,bocto:octo,bquint:quint,rrail:railMemory,
  qgrow:growing,qlane:lane,qretry:retry,qseed:generations,qspan:remoteHead,qfront:fastest,rdrum:drum,rlive:liveSwitch,btwist:twist,btorch:torch,
  qbinary:retriedClock,qfour:retriedClock,
  qtrigger:triggerClock,qfree:freeClock,qchord:freeClock,qport:portClock,qflag:flagClock,qreturn:returnClock,reel:reelClock,loopback,triplet,fourtag:tagRun,station4:fourRun,taglink:linkRun,poll:pollRun,rivet:rivetRun,scanmeter:meterRun,thirteen:meterRun,meter:meterRun,recall85:recallRun,plane:cadenceRun,vote:voteRun,cadence:cadenceRun,exchange:tripwireRun,repetition:repetitionRun,pairfeed:pairfeedRun,forge:forgeRun,tripwire:tripwireRun,wheel:wheelRun,holly:hollyRun,qduo:directClock,qneedle:directClock,
  qpocket:pocket,qstop:stopClock,
  qmatch:islands,qislands:islands,qspruce:spruce,
  qreader:reader,qalias:alias,qpanel:panel,qcut:panel,qgrove:panel,
  qendless:productive,qrestore:restored,qduet:duetWord,qmast:mast,qrunway:runway,qcanopy:runway,qfork:fork,racorn:acorn,bwell:well,bchain2:selectNext,rpair:diagonal,
  qcanal:canal,qnor:queueNor,qrearm:rearm,bgrow:growth,sparse,
  qtwin:queueTwin,qswitch:queueSwitch,shutter,brelay:bellRelay,batch,
  qcycle:sentry,qfirst:sentry,qsieve:sieve,aperture,bstation:bellStation,
  stopcell,siren,bell,qcontact,tagqueue,tagmark,tide,walk,slots,reclaim:slots,
  threegate,equity,sweepread:sweepReturn,tritloop:sweepReturn,
  renew,balances,gray,deck,listen,
  writeback,
  twowrites,routed,glider,seam,duplex,
  fourkey,carryscan,walltest,
  rayread,shuttle,ribbon,mxprogram:mixer,mxloop:mixer,mxalarm:arrival,
  cascade:quad,quadpair:quad,quadrecall:quad,quadlag:quad,quadops:quad,
  vault:repeat,speednand:repeat,sampler,cues,journey:trip,lasting:phase,
  dfa:duet,duetgates:duet,duetloop:duet,duetwatch:duet,
  gatepair:writes,writegate:writes,write:writes,
  scanner:stationary,scanraw:stationary,
  fourpass:subtract,twopass:subtract,rate:slowdown,rhythm:slowdown,stagger:slowdown,
  junction,eqcounter:junction,port,
  compass:bearing,borrow,addressed:options,far:crossing,quarter:crossing,distance,
  marked,outpost,remotegate:outpost,returnline:outpost,
  counted,
  remote:station,quad:station,radial,pace,timed,transit,switch:switches,contact,ripple,dyadic,
  unary:counter,policy:counter,handoff:counter,counterflip:counter,
  dualread:decoder,third:decoder,drive:decoder,bankroute:bankRead,bankpoll:bankRead,bankflip:bankRead,
  compose,outputs:compose,travelpair:travel,frontnor:travel,
  recall:accumulator,reload,tasks:reload,storecmd:accumulator,select:accumulator,
  quick:periodic,gate8:periodic,chain8:periodic,beacon:choice,
  front,live,twin,target,supply:target,mini:target
};
export const controllerEdits=["qbinary","qfour","qtrigger","qfree","qport","qduo","qneedle","qpocket","qstop","qmatch","qislands","qspruce","qpanel","qcut","qgrove","qendless","qduet","qmast","qrunway","qcanopy","qfork","racorn","bwell","bchain2","qgrow","qlane","qretry","btwist","qseed","qspan","rdrum","rlive","qecho","qdock","qbeat","bquint","rrail","qsync","qcompare","qsplit","qpace","qdirect","qchild","qswap","qsum","qthree","bglimpse","bselect","bpair","qpriority","qcommon","qcopy","bdot","bcollide","bcut","qcanal","qnor","qrearm","qtwin","qswitch","brelay","qcycle","qfirst","qsieve","bstation","aperture","qcontact","walk","slots","reclaim","threegate","equity","sweepread","tritloop","renew","balances","gray","writeback","shuttle","ribbon","mxloop","cascade","quadpair","quadrecall","quadlag","vault","speednand","sampler","journey","duetgates","duetloop","duetwatch","gatepair","writegate","scanraw","fourpass","twopass","rate","rhythm","stagger","eqcounter","port","borrow","addressed","far","quarter","marked","outpost","remotegate","returnline","counted","remote","quad","radial","pace","switch","contact","counterflip","drive","bankflip","compose","outputs","recall","quick","live","twin","target","supply","mini"];
