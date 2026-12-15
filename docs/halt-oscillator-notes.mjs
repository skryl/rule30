export const titles={
  qpocket:["When does an empty queue break the clock?",
    "The program consumes one bit per command. A 1 appends the current rule. Watch the moving empty test and compare it with the fixed oscillator at site 2.",
    "Try 00 or 10 to empty the queue. Try 01 or 11 to keep writing forever. Flip the release cell in a separate diagnostic run."],
  qstop:["Can the clock recover after a mark?",
    "The tag program copies every flag before testing it. Each hit produces 0001 at sites 0 through 3. The first hit permanently breaks an eleven-tick oscillator at site 5.",
    "Enter 1, 2, 4, 8 or 16 bits. Compare 0110 with 0000. Use 0110/2 to select flag 2 for an edit. Number flags from zero."],
};

export const notes={
  qpocket:["Read the new bit before halting",
    "The three slots append 1, 01 and the empty word. On 10, slot 0 writes a new 1. Slot 1 reads 0 and slot 2 consumes the new 1. The queue is now empty. The empty test goes high at site 32,906.",
    "On 11 the same appointment falls between genuine commands. The key stays low and the queue goes on to write forever. Two consecutive zeros at site 2 detect exhaustion on all four inputs. The 11-tick comparison explains why.",
    "One raw Queue seed serves all four runs. The first bit sets space for a possible extra command, while both bits determine the initial Queue launch. The simulation theorem proves every move. The preset appointments limit this example to two-bit tapes.",
    "FORWARD_LOOM_POCKET",
    ["ForwardLoomPocketWatch","Pocket.forever",61],
    ["ForwardLoomPocketWatch","Pocket.twoZeros",53],
    ["ForwardLoomPocketRun","Pocket.highAtEnd",69],
    ["ForwardLoomPocketRun","Pocket.movement",38],
    ["ForwardLoomPocketEdit","Pocket.veto",80],
    ["ForwardLoomPocketEdit","Pocket.force",83],
    ["ForwardLoomPocketSimulation","Pocket.initialized",57],
    ["ForwardLoomPocketCode","Pocket.size",54]],
  qstop:["A permanent memory of the first hit",
    "The program has six slots. The sixth marks a 1. A growing prefix keeps the flags away from that slot while they are being copied. The number of flags sets the test positions. No first-hit time is supplied.",
    "Site 5 repeats 01100100111 until a high is missing, completing 000. On 0110 the first spatial report comes at tick 1,005. Flip site 4 at 1,008. The earlier report remains, but site 5 now misses its first high on the next flag.",
    "Each flag enters an eleven-tick trial following a neutral trial. The input comes from the initial patch. The proof relates individual operands to generated heads and all reports to marked slots. The source never empties. This family tests for a marked command, and the prepared flags impose a finite schedule.",
    "QUICK_STOP",
    ["QuickStopFlagsFifth","Flags.exact",13],
    ["QuickStopFlagsFifth","Flags.signal",31],
    ["QuickStopFlagsFifth","Flags.record",20],
    ["QuickStopFlagsFifth","Flags.durable",44],
    ["QuickStopFlagsFifth","Flags.running",49],
    ["QuickStopFlagsEdit","Flags.Switch.history",66],
    ["QuickStopFlagsCode","Flags.observed",86],
    ["QuickStopFlagsLive","Flags.generated",116],
    ["QuickStopFlagsRow","Flags.functional",37]],
};

export const steps={
  qpocket:[["10",3272,"Read the generated one","Read"],
    ["10",3784,"The empty test","Key"],
    ["10",69592,"Miss the high","00"],
    ["11",69592,"The high returns","Live"],
    ["00",4274,"Earlier exhaustion","00"],
    ["01",4296,"Keep writing","Live"]],
  qstop:[["0110",1005,"First 0001","Hit"],
    ["0110",1008,"Change the future","Bit"],
    ["0110",1009,"First 000","Loss"],
    ["0110",1028,"One more report","Hit"],
    ["0001",1053,"Last flag","Loss"],
    ["0000",1166,"Forever in step","Quiet"]],
};

export function results(rev,run){
  return [
    ["True exhaustion at site 2",[
      ["The same column for every input","The clock at site 2 repeats 01111011111 forever exactly when this two-bit program never empties.",["ForwardLoomPocketWatch","Pocket.forever",rev,61],run("qpocket",69592,"11")],
      ["Two zeros mean exhaustion","In each of the four executions the first pair of zeros ends on the first missing high.",["ForwardLoomPocketWatch","Pocket.twoZeros",rev,53],run("qpocket",4274,"00")],
      ["The real empty bit starts the wave","On 10 the queue writes one new symbol, consumes it and sends the terminal test directly into the key.",["ForwardLoomPocketRun","Pocket.highAtEnd",rev,69],run("qpocket",3784)],
      ["Every real launch on one row","Each nonempty launch has one uniquely determined positive wait until the next move. This includes both infinite executions.",["ForwardLoomPocketRun","Pocket.movement",rev,38],run("qpocket",3080,"11")],
      ["Cancel the missing beat","Flip only the release cell at exhaustion. The clock stays in phase forever, even if every cell farther east is changed too.",["ForwardLoomPocketEdit","Pocket.veto",rev,80],run("qpocket",3784)],
      ["Force a break on a live tape","Flip the same cell on 11 and the clock misses its high at the same date as on 10.",["ForwardLoomPocketEdit","Pocket.force",rev,83],run("qpocket",69592,"11")],
      ["All two-bit tapes","A single spatial alarm at sites 1, 2 and 3 recognizes true queue exhaustion on every two-bit input.",["ForwardLoomPocketSimulation","Pocket.initialized",rev,57],run("qpocket",69591)],
      ["Different widths, fixed readout","The patches use 1,838 or 29,153 cells and a common pair of periodic exteriors. The observer stays at site 2.",["ForwardLoomPocketCode","Pocket.size",rev,54],run("qpocket",216,"00")],
    ]],
    ["A permanent break at site 5",[
      ["A mark breaks the clock forever","The first 000 at site 5 means a marked command has occurred in the six-slot tag program.",["QuickStopFlagsFifth","Flags.exact",rev,13],run("qstop",1009)],
      ["No return to the old rhythm","Every 32-tick window from the break onward contains two different samples eleven ticks apart.",["QuickStopFlagsFifth","Flags.signal",rev,31],run("qstop",1166)],
      ["One bit of permanent memory","Compare consecutive complete cycles. A mismatch records at least one hit through the newer cycle.",["QuickStopFlagsFifth","Flags.record",rev,20],run("qstop",1028)],
      ["Possible later periods","A new eventual period, if one exists, must be divisible by eleven and at least 22.",["QuickStopFlagsFifth","Flags.durable",rev,44],run("qstop",1166)],
      ["No marks, no loss of phase","All-zero flags produce the exact eleven-tick word for all time, while the program keeps growing.",["QuickStopFlagsFifth","Flags.running",rev,49],run("qstop",1166,"0000")],
      ["One edit changes the future","Flip site 4 before a possible break. Every subsequent row matches the run with the corresponding input flag toggled.",["QuickStopFlagsEdit","Flags.Switch.history",rev,66],run("qstop",1008)],
      ["A spatial report for every hit","Sites 0 through 3 show 0001 exactly once per positive flag. Later positives still report after the first break.",["QuickStopFlagsCode","Flags.observed",rev,86],run("qstop",1028)],
      ["The tested letters were written","Each flag is copied in earlier generations. The proof identifies the earlier appendant that produced each tested head.",["QuickStopFlagsLive","Flags.generated",rev,116],run("qstop",1048,"0001")],
      ["One source state per physical row","Within the proved simulation, an evolving row determines one source configuration even after a mark.",["QuickStopFlagsRow","Flags.functional",rev,37],run("qstop",1031)],
    ]],
  ];
}
