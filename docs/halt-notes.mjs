export const haltRevision="40a62d36a6d29567164dcf708da6ad4a29264406";

export const haltTitles={
  bstation:["One cell changes the verdict",
    "Two starting rows differ only at site 48. One generates a mark. The other keeps writing forever. Watch how the fixed alarm ignores earlier pulses.",
    "Enter 1 or 10. Flip site 444 at tick 396 in a diagnostic copy to switch the outcome on either tape."],
  qcycle:["A mark or an endless loop?",
    "The first instruction writes 10 when it reads a one. The second reports on a one. Watch for 01 at sites 0 and 1, even between commands.",
    "Try 1 to generate a mark. Try 10 for an endless silent loop. Any tape of up to two bits works. Use − for empty."],
  qfirst:["Which write caused the alarm?",
    "One instruction can generate the first marked symbol. Test whether the signal at the fixed pair could have come from that symbol.",
    "Try 1 for a generated mark or 10 for a late mark. Enter up to two bits or − for empty."],
  qsieve:["Four false starts",
    "The short word 10100 appears twice before the first write and twice more on the positive run. Watch all 27 cells of the receiver to see which contact counts.",
    "Compare 1, 0 and − for empty. On input 1, flip just the newly written cell. The detector stays in place."],
  aperture:["A mark from the second pass",
    "The program can only mark a symbol it writes itself. Follow a bit from the input tiles through a fixed sender to the first 01 at sites −1 and 0.",
    "Enter 1 to 32 bits. Compare 0010 and 0000. Change the first one to move the report in time."],
};

export const haltNotes={
  bstation:["Where the mark is made",
    "On input 1 the first slot consumes the one and writes a new one. The marked slot then sees that new one. On input 10 it sees the zero from the original tape, and the tape returns to 10 after three commands.",
    "Compare tick 136 on input 10 with 396 on input 1. Every moving site from the first selected tap to the right agrees. The pair at sites 0 and 1 distinguishes the trajectories later. It checks every tick.",
    "The external observer reads five moving cells at ticks 0, 396, 472, 568, 648 and then repeats the last three times with 312 added each cycle. The three highlighted taps test for 011 at a selected launch. The physical alarm ignores this schedule. Only these two tapes are proved.",
    "COMPASS_BELL_CREST_STATION",["CompassBellCrestStationProof","Station.intrinsic",26],["CompassBellCrestStation","Station.lowerWire",59],["CompassBellCrestStationState","Station.simulation",83]],
  qcycle:["Silence while the tape keeps growing back",
    "Read one bit, remove it, then move to the other slot. On a one the first slot appends 10 and the other appends 00. A mark means the second slot is about to consume a one. Empty tape stays silent.",
    "On tape 1 a new one becomes the first marked head. Flip the cell at site 362 just after tick 305 to prevent the alarm. On tape 10 the commands cycle through 10 and 010 forever. This receiver closes permanently by tick 3,330.",
    "The physical detector checks one fixed pair every tick. A separate reader reconstructs the tape from a moving band. On the loop it reads 10 at ticks 39 × 64ⁱ − 39 and 010 at 2,472 × 64ⁱ − 39 for all i starting at zero. The alarm result covers seven initial tapes.",
    "WATCH_HEAD_CYCLE",["WatchHeadCycleRun","Cycle.correct",102],["WatchHeadCycleLoop","Cycle.words",28],["WatchHeadCycleTap","Cycle.suppress",34]],
  qfirst:["A test of cause and effect",
    "On a one, the first slot appends 1 and the second appends 0. Reading a one in the second slot is the mark. The separate Rule 30 detector looks for 01 at sites 0 and 1, starting at tick zero.",
    "For input 10 the first mark is on the fourth command. Its site is too far away to affect the report. Flipping an earlier cell at tick 1,540 does change the result. For input 1 the first mark itself can affect the report.",
    "The general reader uses the period of the moving header. Here it is four ticks. A light cone bounds how quickly a change can propagate. The marked cell at site 14,217 at tick 14,180 cannot reach site 1 by tick 18,260.",
    "WATCH_HEAD_FIRST",["WatchHeadFirstPulse","FirstMark.exactAlarm",64],["WatchHeadFirstReach","FirstMark.tooLate",62]],
  qsieve:["What rearming looks like",
    "A contact at tick 16 returns at 18. The receiver resets by 20. On input 1 this happens again at 2,756 and 2,758. The first full match comes at tick 3,036.",
    "The marked tap is written at tick 196. Flipping it in a diagnostic copy prevents every future match. The two early pulses still appear.",
    "The test is 111100010111010101001000000 at sites 7 through 33. A repeated pair of misses can restore the low receiver for another round. The general proof assumes a condition on the next prefix at each exit. The concrete proof checks that condition on the empty tape and both one-bit tapes.",
    "WATCH_HEAD_SIEVE_DRIVEN",["WatchHeadSieveDriven","Driven.exact",77],["WatchHeadSieveTransmit","Driven.suppression",57],["WatchHeadSieveMachine","Sieve.exactController",67]],
  aperture:["When does the first one arrive?",
    "A bit b becomes 1b000 on the starting tape. The five slots append 10000, 00001, nothing, nothing and nothing on a one. Zeros just disappear. The last slot is marked. No starting group has a one there.",
    "A data one writes the first group ending in a one. On all-zero input the tape returns to its initial state and the detector stays silent. This family asks whether the input contains a one. It cannot express an arbitrary program.",
    "For n data bits with the first one at index i from zero, the mark occurs at step j = 5n + 5i + 9. The fixed 01 detector first fires at tick 6j + 1. A diagnostic flip at the sender delays that report three ticks. Every all-zero message gives the same periodic board.",
    "COMPASS_BELL_APERTURE",["CompassBellApertureLaunch","Generated.pair_timed",91],["CompassBellApertureTrial","Probe.diagnostic",105]],
};

export function haltTimeline(s,link){
  const list={
    bstation:[["1",6,"An early pulse","Ignore"],["10",136,"Same upper half","Ignore"],["1",396,"A fresh marked one","Read"],
      ["10",396,"A zero at the head","Miss"],["1",3740,"The stationary pair","Alarm"],["10",3880,"A silent cycle","Quiet"]],
    qcycle:[["1",305,"A generated one","Write"],["1",2140,"First report","01"],["10",2433,"Tape 010","Zero"],
      ["11",2433,"Same site and tick","One"],["10",3330,"The endless loop","Quiet"],["00",4780,"The tape is empty","Quiet"]],
    qfirst:[["1",196,"Generate a mark","Write"],["10",1540,"A bit that matters","Saved"],
      ["10",14180,"The first mark","Late"],["10",18260,"The fixed pair","01"]],
    qsieve:[["1",16,"A short pulse","Miss"],["1",196,"New marked cell","Write"],["1",2758,"Fourth rejected contact","Miss"],
      ["1",3036,"The full match","Alarm"],["0",1260,"No future match","Quiet"]],
    aperture:[["1000",175,"First data bit","01"],["0010",72,"Stored at site 65","Write"],
      ["0010",235,"Third data bit","01"],["0000",300,"A repeating source","Quiet"]],
  };
  return '<h2>Compare ordinary runs</h2><div class="revisit-list">'+
    list[s.mode].map(([word,t,name,tag])=>link(s.mode,word,0,t,name,tag)).join("")+"</div>";
}

const run=(mode,t,word="")=>"circuits?demo=growth&mode="+mode+"&t="+t+(word?"&word="+word:"");
export const haltResults=[
  ["First marks and live negative tests",[
    ["A generated Bell mark and a stationary pair","Two inputs differ at one site. A mark on input 1 gives the first report at tick 3,740. Input 10 repeats forever without reporting.",["CompassBellCrestStationProof","Station.intrinsic",haltRevision,26],run("bstation",3740)],
    ["One diagnostic bit can switch either verdict","At tick 396 set site 444 to zero or one. On either of the two tapes this determines the future alarm. The ordinary trajectories need no change.",["CompassBellCrestStation","Station.lowerWire",haltRevision,59],run("bstation",396,"10")],
    ["The same right half can be misleading","At 136 on tape 10 and 396 on tape 1 the complete right halves agree relative to the decoder. Only the latter corresponds to a genuine mark.",["CompassBellCrestStationScope","Station.sameExterior",haltRevision,103],run("bstation",136,"10")],
    ["Unbounded prior appends on a restricted input family","Flare handles arbitrarily many writes before a generated first mark. The negative continues writing forever. The layout prepares a prefix of known length.",["CompassQueueFlareRelayResult","Relay.unbounded",haltRevision,73]],
    ["A generated one controls a fixed alarm","The table writes 10 or 00. On all seven tapes up to length two, the pair 01 at sites 0 and 1 appears exactly when the second slot encounters a one.",["WatchHeadCycleRun","Cycle.correct",haltRevision,102],run("qcycle",2140)],
    ["A live loop stays silent","On tape 10 a write and a pop repeat forever. The source never exhausts its tape. The alarm enters permanent silence by tick 3,330.",["WatchHeadCycleLoop","Cycle.perpetual",haltRevision,56],run("qcycle",3330,"10")],
    ["Three single-cell tests of causality","Inverting the physical head bit on the first marked command suppresses every positive in this seven-tape family. All three interventions are separate diagnostic copies.",["WatchHeadCycleTap","Cycle.suppress",haltRevision,34],run("qcycle",305)],
    ["A mark on the fourth launch","For the table that writes 1 or 0, a receiver recognizes every input through length two. Tape 10 reaches its first mark on the fourth launch.",["WatchHeadFirstPulse","FirstMark.exactAlarm",haltRevision,64],run("qfirst",14180)],
    ["Too late for the last write to matter","A light cone rules out the last marked site as the cause of the report on 10. Flipping an earlier write can prevent that same report.",["WatchHeadFirstReach","FirstMark.tooLate",haltRevision,62],run("qfirst",1540)],
    ["Four rejected contacts before the first report","A recurring guard rejects two pairs of pulses on input 1. It reports at 3,036 and is silent on 0 and empty tape.",["WatchHeadSieveDriven","Driven.exact",haltRevision,77],run("qsieve",3036)],
    ["A guard can reset after any number of misses","The guard works for arbitrarily many short returns under local conditions. Proving those conditions on general Queue histories is still open.",["WatchHeadSieveMachine","Sieve.exactController",haltRevision,67],run("qsieve",2758)],
    ["Any number of zero commands","A fixed Flare receiver waits through an arbitrary prefix of zeros. The layout uses the prefix length. The preceding commands cannot append.",["CompassQueueFlareVerdict","Prefix.unbounded",haltRevision,157]],
  ]],
  ["Which work is still external?",[
    ["Use the physical header period","Queue can run with the actual period of its header in the moving frame. An external observer still selects bands and computes launch intervals.",["CompassQueueFastRun","Clock.observer",haltRevision,109],run("qfirst",196,"1")],
    ["Bell without a launch list","Crest follows successive physical rows. It recognizes every marked cyclic tag table via Drain, using external addresses, a saved record and tests of unbounded duration.",["CompassBellCrest","Scan.pair_signal",haltRevision,104]],
    ["One moving row can give opposite verdicts","Crest can see the very same moving row at a genuine launch and at another pulse. Its address history still does essential work.",["CompassBellCrestExample","Example.common",haltRevision,132]],
    ["A fixed pair after the first pass","For a five-command family, the first marked step j gives the first 01 at sites −1 and 0 at tick 6j + 1. The decision reduces to whether the input contains a one.",["CompassBellApertureLaunch","Generated.pair_timed",haltRevision,91],run("aperture",235)],
    ["A single sender handles successive bits","A fixed site within each layout carries each data bit through the first one. Inverting that one delays the alarm three ticks.",["CompassBellApertureTrial","Probe.diagnostic",haltRevision,105],run("aperture",72)],
    ["A physical gate chain for a decidable table","The Loom circuit handles all tapes of a three-command program. The input length selects which bits the encoder connects to the chain.",["ForwardLoomCyclicAlarm","Cyclic.exact_halt",haltRevision,103]],
    ["Spatial and temporal detectors agree","The first marked command q of a paired input gives the first seven-cell match and first eight-tick match at 47(q + 1). A finite input test determines the answer.",["ForwardLoomClock","Corridor.exact_date",haltRevision,50]],
    ["A launch meets a stored bit","A pulse travels through any number of tiles. Seven fixed cells report exactly once if both installed bits are one. The receiver is calibrated to the distance.",["HiddenTileAlarm","Station.verdict",haltRevision,70]],
  ]],
];
