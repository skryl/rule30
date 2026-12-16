export const titles={
  qsum:["Add two bits, then program the result",
    "Two actual cells become the sum and carry. Feed that result to a three-state register and decide which state sounds the alarm.",
    "Use two bits, / and 4 to 8 operations. Try 11/ssss for carry, then 10/scms for sum. S swaps, C cycles and M merges."],
  qthree:["Recognize three bits in one pass",
    "Three moving taps supply a test for 010 and a copy of the last bit. Reuse both in the same register.",
    "Enter three bits, / and 5 to 8 operations from s, c and m. Try 010/ssssss and 011/ssssss."],
  bglimpse:["Read the head at the alarm itself",
    "A live head reaches the detector through a second site carrying its complement. Change either one to test what causes the report.",
    "Enter 17 or 12, a visit from 0 to 20 and up to 20 bits or −. Separate with /. Compare 17/2/1011010 and 12/2/0011."],
  bselect:["Let a collision control the next gate",
    "Two distant inputs set an equality bit at site 17. A second circuit reads this new bit. The diagnostic edits only the result of the first gate.",
    "Enter distance 0 to 20, xor or xnor and two bits. Separate with /. Compare 0/xor/10 with 0/xnor/10."],
  bpair:["Program two computed cells",
    "The same two inputs compute implication and equality. Choose any Boolean table for the next stage. The detector reads 01 on every tick.",
    "Use distance / table / flip site / inputs. Try 0/6/2/01 or 0/4/17/10. Distance 0 to 20, table 0 to 15, site 2 or 17."],
};

export const notes={
  qsum:["From two bits to three states",
    "The input cells are six sites apart. At tick 20 the sum and carry occupy two cells with one site between them. No other input cells change. The register interprets 01 as A, 00 as B and 10 as C.",
    "S exchanges A and B. C advances A to B, B to C and C to A. M takes A to B and both B and C to C. Four instructions suffice for every transformation of these three states.",
    "After L operations, A produces 0011 at sites −2 through 1 at tick 5,434 L + 36. The detector never matches on either other state. The browser shows a finite light cone. The Lean proof covers permanent silence.",
    "COMPASS_QUEUE_FLARE_TWIN",["CompassQueueFlareTwin","Twin.sample",48],["CompassQueueFlareTwinResult","Twin.observe",49]],
  qthree:["Read three physical queue positions",
    "At period 64 the queue launch word has three independent taps. The first two physical cells contain the complements of a and b. The last contains c. Only these sites vary for a fixed script.",
    "At tick 23 the register holds c and (NOT a) AND b AND (NOT c). Thus 010 gives A, any word ending in one gives C, and the rest give B. The same S, C and M operations now act on these three states.",
    "A stationary 0011 reports the final state A at tick 5,434 L + 39. A separate compilation for the cyclic program 0, 1, empty uses this register. It misses the generated mark on 00001. The raw scripts here let you build your own test.",
    "COMPASS_QUEUE_FLARE_THREE",["CompassQueueFlareThree","Three.sample",50],["CompassQueueFlareThreeResult","Three.observe",49],["CompassQueueFlareThreeAlarm","Triplet.exact",79]],
  bglimpse:["Two adjacent cells monitor every tape",
    "The cyclic table is 1, 1, 01, marking a one at phase one. Commands in each group of three start 26, 26 and 234 ticks apart. The interpreter on screen illustrates those steps independently of the fixed detector.",
    "At tick 286k + 11 site 17 carries the head. Eleven ticks later site 12 carries its complement. Four ticks after that, sites 7 and 8 show zero followed by the head. No earlier pair can give a false alarm.",
    "An edit at either site reverses the report for this visit. The unedited proof covers every input, including infinite silent runs. Preparing the row uses a finite-state description specific to this table.",
    "COMPASS_BELL_CREST_GLIMPSE",["CompassBellCrestGlimpseRibbon","Glimpse.directCertificate",111],["CompassBellCrestGlimpseHead","Glimpse.line",35]],
  bselect:["A gate acts on the result of another gate",
    "The only inputs are two sites at 1,037 + 15n and 1,052 + 15n. A logical one lowers its site. These changes travel through a background with spatial period fifteen.",
    "At tick 5,901 + 70n, site 17 holds equality. A list of 53 pulses chooses XOR or XNOR. A positive result triggers 01 at the origin at tick 5,954 + 70n. All other runs stay silent forever.",
    "Changing the computed bit exchanges the outcomes in every context. The program comes from a finite strip to the west. Its read time depends on distance alone.",
    "COMPASS_BELL_SEVEN_FEEDBACK",["CompassBellApertureSevenRead","Edge.generated",90],["CompassBellApertureSevenFeedback","Edge.written",72],["CompassBellApertureSevenMounted","Edge.programmed",134]],
  bpair:["Sixteen tables on three ordinary input pairs",
    "Site 2 holds u = (NOT a) OR b. Site 17 holds v = (a equals b). The physical selector applies the gate numbered 0 to 15, reading bit u + 2v with the least significant bit first.",
    "Inputs 00 and 11 both give 11. Input 01 gives 10. Input 10 gives 00. Only the diagnostic supplies 01. Try 0/4/17/10 and flip site 17 to activate that fourth entry.",
    "A selected one gives a first 01 at tick 5,956 + 70n. A selected zero excludes all future reports. All 16 operations act on the generated operands. Together they distinguish eight predicates of the original two input bits.",
    "COMPASS_BELL_SEVEN_FEEDBACK",["CompassBellApertureSevenPairCircuit","PairGate.final",108],["CompassBellApertureSevenPairCircuit","PairGate.allMaps",117],["CompassBellApertureSevenPairCircuit","PairGate.arbitrary",47]],
};

export const steps={
  qsum:[["11/ssss",20,"Add 1 and 1","Add"],["11/ssss",98,"First swap","Step 1"],["11/ssss",21772,"Carry alarm","Alarm"],
    ["01/ssss",21816,"No carry","Quiet"],["10/scms",21772,"Select sum","Alarm"]],
  qthree:[["010/ssssss",23,"Find 010","Test"],["010/ssssss",491,"Six swaps later","Step 6"],["010/ssssss",32643,"Match","Alarm"],["011/ssssss",32687,"Third bit high","Quiet"]],
  bglimpse:[["17/2/1011010",312,"Second miss","Miss"],["17/2/1011010",583,"Actual head","Head"],["12/2/1011010",594,"Complement","Invert"],
    ["17/2/1011010",598,"First marked visit","Alarm"],["12/2/0011",598,"A silent tape","Miss"]],
  bselect:[["0/xor/10",5901,"Compute equality","Read"],["0/xor/10",5954,"Report inequality","Alarm"],
    ["0/xnor/10",5954,"Reverse the test","Quiet"],["3/xnor/11",6164,"Move both farther","Alarm"]],
  bpair:[["0/6/2/01",5901,"Two generated bits","Read"],["0/6/2/01",5902,"Read table 6","Select"],
    ["0/6/2/01",5956,"XOR on 10","Alarm"],["0/6/17/11",5956,"XOR on 11","Quiet"],["0/4/17/10",5901,"Try the fourth pair","Read"]],
};

export function results(rev,run){
  return [
    ["What can the next gate read?",[
      ["Program the sum and carry","Two queue sites produce a half adder. Track both indicators after any prefix of a three-state program.",["CompassQueueFlareTwinResult","Twin.observe",rev,49],run("qsum",20)],
      ["A literal three-input test","Three independent sites give 010 detection and a copy of the last bit. Both can be reused by further instructions.",["CompassQueueFlareThree","Three.sample",rev,50],run("qthree",23)],
      ["A head beside a zero","On all inputs to the table 1, 1, 01, site 8 is the live head at every monitored command. An adjacent 01 is the first mark.",["CompassBellCrestGlimpseRibbon","Glimpse.directCertificate",rev,111],run("bglimpse",598)],
      ["Two points where the head can change","Toggle the head at site 17 or its complement at site 12. Either change reverses this visit’s verdict.",["CompassBellCrestGlimpseHead","Glimpse.line",rev,35],run("bglimpse",594,"12/2/1011010")],
      ["The collision produces an equality bit","The result at site 17 can select either alarm outcome after arbitrarily long travel. The read time is installed in advance.",["CompassBellApertureSevenFeedback","Edge.written",rev,72],run("bselect",5901)],
      ["All 16 gates on two new bits","Sites 2 and 17 compute implication and equality. The physical selector applies any truth table to that pair.",["CompassBellApertureSevenPairCircuit","PairGate.allMaps",rev,117],run("bpair",5901)],
      ["The missing operand pair","Three pairs arise naturally. Both sites can be set independently in diagnostic runs. All four pairs select the correct entry.",["CompassBellApertureSevenPairCircuit","PairGate.arbitrary",rev,47],run("bpair",5901,"0/4/17/10")],
    ]],
    ["Can a late arrival come from an early decision?",[
      ["A mark after two full passes","One changed queue cell distinguishes a perpetual writer from a mark after two generations. The three input taps were read at tick 22.",["CompassQueueFlareCascadePair","Cascade.paired",rev,155]],
      ["Every input of a growing program","The cyclic table 100, 1, empty has an exact four-cell alarm for every tape. A length-only delay lets the source reach its mark first.",["CompassQueueFlareCascadeRun","Cascade.correct",rev,99]],
      ["Timing after arbitrarily many actual writes","The phase clock reports during the first marked command even when active writes precede it. The sender decides at tick 180. Input length sets the delay.",["WatchHeadCanalCadenceAlarm","Cadence.firstMark",rev,32]],
    ]],
  ];
}
