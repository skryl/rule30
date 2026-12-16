import {GATES} from "./engine.mjs";

// One entry describes a physical example. The term and the experiment
// have separate names because a circuit can use several structures.
const span=(lo,n)=>Array.from({length:n},(_,i)=>lo+i);
const strip="WATCH_HEAD_CANAL_RETURN",stations="WATCH_HEAD_CANAL_EXTENSION";
const flag="WATCH_HEAD_CANAL_CHIME",fifo="QUICK_STOP_LOOPBACK",tape="FORWARD_LOOM_REEL";
const port="COMPASS_BELL_SEVEN_SOUND_PORT",queue="COMPASS_QUEUE";
export const topics={
  signals:"Move signals",time:"Keep time",memory:"Store data",queue:"Run a queue",
  logic:"Compute",control:"Choose a path",read:"Read a result",space:"Build a row",
};
export const terms=[];
let topic="signals";
// Retain the original URL and search aliases when a term gets a clearer label.
function entry(label,scene,tick,sites,meaning,watch,file,aliases="",back=32){
  const [key,name]=Array.isArray(label)?label:[label,label];
  if(key!==name)aliases+=" "+key;
  const id=key.toLowerCase().replace(/[^a-z0-9]+/g,"-").replace(/-$/,"");
  terms.push({id,topic,name,meaning,watch,file,aliases,scene,tick,sites,back});
}

entry("Station","qreturn",1297,[82,83],
  "A fixed place where a signal can arrive. Here, neighboring stations are 41 cells apart.",
  "Watch sites 82 and 83. Their first 01 marks arrival at station 2. The cells change while the address stays put.",strip,"waypoint fixed location");
entry("Relay","qreturn",1297,span(83,16),
  "A transfer in which one station recreates a signal sent from another.",
  "The packet starts at sites 124–139. After 129 ticks the same 16 bits appear at 83–98. This is one hop.",strip,"hop handoff transmission",129);
entry("Packet","qreturn",1168,span(124,16),
  "A group of cells that carries information together. This one triggers a return to the left.",
  "Read 1101101101010000 just east of site 123. With the right strip behind it, these 16 bits suffice for delivery.",strip,"0xadb pulse return signal");
entry(["Canal","Periodic relay channel"],"qcanal",1529,[0,1],
  "The 533-cell repeating medium that carries a particular alarm to the west. Its clock repeats every 13 ticks.",
  "The sending station is 123. Three hops bring the first 01 to the pair at 0 and 1.","WATCH_HEAD_CANAL","wall station clock strip");
entry("Clock strip","qreturn:BUILD",128,span(5766,16),
  "An interval of cells that follow a common clock pattern. Repeated sections can provide places for a packet to land.",
  "The last two 41-cell blocks start blank. A prepared patch brings both into phase by tick 128. The preparation time was set in advance.",stations,"extension medium road corridor growing",128);
entry("Sender","qreturn",1168,[123,124],
  "The part of a run where a local event starts a traveling signal.",
  "The queue wrote four bits at tick 170. Now the pair at the sending station turns to 01 and a westbound packet forms.",strip,"launch transmitter");
entry("Receiver","qreturn",1556,[-3,-2,-1,0],
  "A fixed region whose cells respond to an incoming signal.",
  "The packet arrives at site 0 on tick 1555. One tick later 0011 has changed to 0010.",strip,"listener detector");
entry("Wake","qreturn",1426,span(83,16),
  "The cells left behind by a passing signal. Their later state matters if the same path must carry another packet.",
  "Start with the packet at sites 83–98. These cells keep changing while a copy reaches 42–57.",strip,"trail residue regeneration",129);
entry(["Rondo","Relayed queue marker"],"qreturn",1192,[112,88,89,90],
  "An experiment where the four-bit marker reappears inside a periodic relay, followed by a local one-symbol queue.",
  "Read offsets 30, 6, 7 and 8 from station 82. They give 0110 just 24 ticks after the sender fires.","TEMPO_FIELD_CARRY_RONDO","regeneration marker local pop",24);
entry("Data wire","wire",96,span(26,9),
  "A channel that preserves the order and value of input bits while moving them past a reader.",
  "Sites 26–34 distinguish a zero, a one and a blank every 48 ticks. This wire uses groups of three tiles.","guide/signals","wire channel transport transmission",48);
entry("Tile","wire",48,span(26,9),
  "A finite block of cells that fits next to other blocks under a specific evolution rule.",
  "Two blocks of 14 cells and one of 20 make each 48-cell symbol. Their order selects the symbol.","guide/signals","clock tile compatible tiling");
entry("Carrier","carrier",19,[-11],
  "A repeating background that preserves a particular moving result.",
  "The two inputs interact once. Read the NAND result again at site 8 minus the tick, every four ticks starting at 7.","guide/signals","glider background");
entry("Port","qflag",1161,[4,5,6,7,8],
  "A group of cells through which a device receives or sends information.",
  "At this input to the clock, the five cells read 00010. The next missing high follows eight ticks later.","WATCH_HEAD_CANAL_PRIME_WIRE","receiver inlet pins");
entry("Pulse","qcanal",1142,[123,124],
  "A short event that can trigger a change elsewhere. On this strip the first 01 marks the front of a packet.",
  "Read the pair at the sender before following the same event to the three stations to its left.","WATCH_HEAD_CANAL","front signal");
entry(["Shuttle","Round-trip write"],"shuttle",324,[1],
  "A write and return path that brings a bit back to the same physical site.",
  "Site 1 receives a write at 302 and is read again at 324. Open the full program to see the later gate.","QUAD_SHUTTLE","reread return");
entry("Copy","glider",393,[135,136],
  "A transfer that makes a second physical reading of a bit available.",
  "A write at site 136 on tick 392 is copied to site 135 on tick 393. Watch the two neighboring cells.","QUAD_GLIDER","fanout glider");
entry(["Canal link","Relay link"],"qreturn:1/0",65,[0,41],
  "The interval between two adjacent stations. The clock on the west leads the other by one tick.",
  "Two uninterrupted columns through tick 65 force all 40 interior sites from tick 12 in this phase. They leave no independent bit there.",
  "WATCH_HEAD_CANAL_BETWEEN","synchronized clocks station strip rigidity",65);
entry(["Tripwire","Relay trigger"],"tripwire",704,[63],
  "A moving computation changes a relay that controls a stationary queue.",
  "The word 100 produced at tick 154 makes site 63 high. In a copy, change the delivery to delay the alarm by four laps. Both runs signal.",
  "QUICK_STOP_TRIPWIRE","moving sender waiting stationary signal");
entry("Inlet","forge",1648,[-53,-51],
  "A pair of sites where a generated record reaches the next writer.",
  "At the inlet these two bits read 01. After 51 ticks, the local output at −1 and 0 reads 11.",
  "FORWARD_LOOM_FORGE_DRIVE","forge input packet second sweep");
entry("Outlet","forge:010100",1971,[62,64],
  "The two sites where another writer emits the pair that will continue along the strip.",
  "Read 01 here. The nine bits starting at site 64 certify a real write. The separate 11 alarm stays quiet.",
  "FORWARD_LOOM_FORGE_DRIVE","moving signal output validity",51);
entry("Repetition code","repetition:101",0,[126,127,128],
  "Three copies of one bit. The middle copy of 111 has been flipped here.",
  "Input 101 still launches the complete send packet on tick 130. Two flipped copies would reverse the decision.",
  "WATCH_HEAD_CANAL_REPETITION","redundancy noise damage bit error correction vote signal");
entry("Corrected packet","repetition:110",259,span(42,16),
  "The same 16 cells reach this relay despite a bad third copy on the input.",
  "All four noisy or clean sends have this exact word. It reaches site 0 another 129 ticks later.",
  "WATCH_HEAD_CANAL_REPETITION","protection correction majority error redundancy noise repair regeneration");
entry("Stop packet","tripwire",904,span(28,4),
  "The four sites read 0101 two ticks into a lap. The ordinary release has already begun.",
  "In a separate test, inserting this word forces a stop at any of 22 phases on a continuing lap. Here the extra high arrives at 978.",
  "QUICK_STOP_TRIPWIRE_PULSE","asynchronous Tripwire arrival phase free stop word release");

entry("Packet exchange","exchange",770,span(28,4),
  "A control packet delivered by a moving queue to a stationary queue that can still keep looping.",
  "Compare 100 and 101. At tick 770 only the last three sites here differ. Exchange them to swap the alarm times.",
  "QUICK_STOP_TRIPWIRE_EXCHANGE","moving sender packet transfer delivery stop command 0101");
entry("Early copy","vote",66977,[1188],
  "A second occurrence of the result at a different cell before the vulnerable write.",
  "Site 1188 gives zero for the first inversion. It is already visible ten ticks before the write at 1184.",
  "HIDDEN_TILE_HOLLY_VOTE","prediction early output tap corrected error noise");
entry("Scan contact","scanmeter",14510,[141153],
  "A bit produced by a queue scan that chooses between sending a packet and keeping the clock running.",
  "On input 01 the scan supplies zero. Try 11 in Circuits. The western program stays exactly the same and the contact is now high.",
  "CYCLIC_SCAN_CANAL","FIFO empty control Coupler survival decision runtime");

entry("Coupler","scanmeter",14510,[141151,141152,141153],
  "A small receiver that converts the level of one input cell into a traveling packet or a permanently quiet station.",
  "The rightmost bit is the control. The 30 cells immediately west of it constitute the fixed setting. A low makes this station send.",
  "COUPLER","input active low packet launch station");

entry("Generated relay","taglink",142,[493,494,495,496,497,498,499,500,501,502,503,504,505,506,507,508],
  "Two conditional appends start a traveling packet only on a halting input.",
  "At the nearest western station the sixteen cells are a standard pulse. Eleven more intermediate stations take it to site zero.",
  "WATCH_HEAD_CANAL_METER_THIRTEEN_LINK",
  "link stop tag write sender 1001");

topic="time";
entry("Oscillator","qreturn:3/0",52,[0],
  "A fixed site or region whose pattern repeats in time. A clock uses that repetition as its reference.",
  "Site 0 repeats a 13-tick pattern forever on this input. The highlighted column stays at the same address.",port,"clock heartbeat timing vertical",52);
entry("Heartbeat","loopback",44,[3],
  "One complete cycle of an oscillator. A departure from the expected cycle can signal a result.",
  "Site 3 repeats 10101111100 as the same two letters are written again. One command fits in one beat.",fifo,"clock rhythm period",44);
entry("Phase","qreturn",39,[0,41],
  "Where a clock is in its cycle. Two sites can have the same period and reach the same state at different times.",
  "The station at 0 leads the one at 41 by one tick. Compare the two highlighted time columns.","WATCH_HEAD_CANAL","offset skew synchronization",39);
entry("Period","reel",442,[0,1,2,3,4,5,6,7],
  "The number of ticks between repetitions of a given pattern or event.",
  "The seven-bit key returns every 442 ticks. The data bit beside it may change at the same instant.",tape,"cycle cadence");
entry("Strobe","loopback",33,[-2,-1,0],
  "A recurring signal that selects an instant to read or update data.",
  "The pattern 001 at sites −2 to 0 identifies every live command boundary, exactly 11 ticks apart.",fifo,"sample mark tick synchronization");
entry("Key","reel",884,span(1,7),
  "A local pattern that announces when nearby data has meaning.",
  "Only sample the letter if these sites read 1101000. The next check uses the same seven sites.",tape,"framing marker clock");
entry("Trial","qport",3423,span(4,5),
  "A recurring chance for a signal to affect an oscillator.",
  "Read the five port cells. Earlier trials pass. This one sends a signal, and the clock loses its high at tick 3431.",port,"pass quiet clock test");
entry("Delay","qport:0",25,[0],
  "Elapsed time between a cause and its observable effect. Here a finite input selects the first missing high.",
  "This is the shortest prepared wait. Change the number of quiet trials in the simulator to delay the loss by multiples of 13.",port,"timer countdown");
entry("Lock","qflag:0100",1169,[0],
  "A set of local states that guarantees the receiver will keep time on every later tick.",
  "This diagnostic changes a written one at tick 170. The receiver enters a quiet set. At 1169 its expected high is still present.","WATCH_HEAD_CANAL_CHIME","silent safe absorbing");
entry("Clock break","loopback:10",43,[3],
  "The first disagreement between an oscillator and its expected sequence.",
  "Site 3 gains an extra high. The last five bits read 11101. Some other clocks signal with a missing high.",fifo,"alarm missing high extra high failure",43);
entry("Clocked return","qreturn",1555,[0,1],
  "A transfer whose arrival is aligned with the receiving clock.",
  "Each 129-tick hop takes one tick less than ten full periods. The one-tick lead of the next station compensates.",strip,"phase match align synchronization");
entry("Missing high","holly",210058,[-850],
  "A tick when an oscillator should produce one and produces zero instead.",
  "Input 101 empties the queue. Compare 111 at the same tick to restore the high. The full vertical word identifies the event without knowing the time.",
  "HIDDEN_TILE_HOLLY_SWITCH","clock break extra low empty tape heartbeat");
entry("Thirteen-tick comparison","repetition:110",389,[0],
  "A single column suffices to detect the message. Compare every reading with one 13 ticks earlier.",
  "This cell was high at tick 376. It is low now. The first mismatch is the same even with one bad input copy.",
  "WATCH_HEAD_CANAL_REPETITION","heartbeat oscillator mismatch corrected signal noise error clock",39);

entry(["Cadence","Head selection clock"],"cadence",30,[3,30],
  "One stationary oscillator whose phase identifies which of two nearby head sites is active.",
  "A high at site 3 selects site 30. Here the head is high too. A 27-tick wait has ended and the next wait is 17 ticks.",
  "QUICK_STOP_CADENCE","synchronized read timing 27 17 head alternation clock");
entry(["Meter clock","Queue clock"],"meter:101",125,[-26],
  "The stationary oscillator beside a two-symbol queue. It normally repeats every 13 ticks.",
  "Look for the first two consecutive lows. On this coded send a high is missing 28 ticks after the receiver empties.",
  "WATCH_HEAD_CANAL_METER","double low clock heartbeat 26 alarm");

entry("Empty command","thirteen",2880,[-11],
  "A command with nothing left to consume. In this receiver it coincides with the first complete alarm.",
  "Read site −11 down the last five rows. Its first 00100 ends at this tick. The source is still growing while the receiver has emptied.",
  "WATCH_HEAD_CANAL_METER_THIRTEEN","exact timing signal stop temporal 00100");

entry("Tag clock","fourtag:00",76353,[-850],
  "A periodic reference that misses a high on the empty tag tape.",
  "Compare 00 and 10. The first two pops empty the tape only on 00. The two starting rows differ at one site.",
  "HIDDEN_TILE_HOLLY_FOUR_TAG",
  "four tag heartbeat");
entry(["Rivet comparison","Periodic input comparison"],"rivet",644,[1,3],
  "Two evolving input cells checked every 26 ticks by a fixed western clock.",
  "After 24 successful tests this pair is 00. Five ticks later the clock loses a high.",
  "COMPASS_BELL_SEVEN_SOUND_RIVET_FREE",
  "Bell fresh data plate unrestricted");
entry("Extra lap","taglink",1685,[2],
  "One rising cell that forecasts the end of the receiving queue.",
  "The first high on these lap samples comes thirteen ticks before the alarm. Lower it once in Circuits to delay the alarm by a lap.",
  "WATCH_HEAD_CANAL_METER_THIRTEEN_LINK",
  "site two gate delay");

topic="memory";
entry("Register","print",8,[-5,0],
  "A small set of cells whose values represent the working state of a program.",
  "The two-bit register moves west. At tick 8 sample sites 3−8 and 8−8. Open the full program to see all 56 instructions.","REGISTER","A B state two bit");
entry("Moving register","moving",12,[-6,-5,-4,-3,-2],
  "A register that is read at a new location after each update.",
  "The five-cell code moves two sites west every four ticks. Its position at tick 12 starts at −6.","MOVING","address relocation displacement");
entry("Trit","packets:trit",216,span(-110,16),
  "A register with three logical values. Two swaps and a merge can realize any of its 27 possible update functions.",
  "At tick 216 the 16-cell register starts at −110. The first swap leaves its initial state of zero unchanged.","PACKETS","ternary three state");
entry("Bit register","packets:bit",156,span(-88,11),
  "Storage for one logical bit. Several cells can encode that single bit.",
  "A set command writes one. At tick 156 the eleven cells starting at −88 hold its code.","PACKETS","state memory");
entry("Latch","deck",104,[0],
  "Storage that keeps a chosen value available for a later operation.",
  "A selector first chooses a value. Site 0 holds the saved result at tick 104. Follow its next two visits in the circuit.","guide/memory","hold remember deck");
entry("Memory bank","bank",5,[5,9],
  "A group of storage locations used by several writes or reads.",
  "The bits started at sites 0 and 4. The same moving paths now hold U XOR V and V at 5 and 9.","BANK","pair save write");
entry("Write","qflag",170,[201,200,198,195],
  "An update that places data in the physical encoding so a later operation can use it.",
  "Four sites in tape order now hold 0110. Changing any one of these four bits in a diagnostic copy stops the later alarm.",flag,"append generated output");
entry("Readback","loopback",33,[22],
  "Using a value that a prior command wrote. A change to the earlier write can test the dependence.",
  "The previous pair carried its second bit at 23 in inverted form. Now site 22 reads that bit as the new head.",fifo,"reread read after write");
entry("Feedback loop","loop",12,[-4],
  "A path that brings an output back as a later input on the same run.",
  "This circuit uses one bit repeatedly. The full simulator lets you flip a stored result once and follow later visits.","LOOP","cycle recirculation");
entry("Storage slot","loopback",22,[18,21,22,23],
  "A place for one logical item. A slot can use separate cells to say whether it is occupied and what it contains.",
  "The first two highlighted cells say there are two items. The next two encode 11 with the second bit inverted.",fifo,"validity flag occupancy capacity");
entry("Record","reel",442,[-26,0],
  "A group of fields that travel together. This queue uses a validity flag and a payload bit.",
  "Flag 1 and payload 0 encode a real zero. A low flag would give a control record instead.",tape,"frame slot");
entry("Tape","reel",884,[-26,0],
  "An ordered sequence of symbols, represented here by successive sections of a repeating strip.",
  "The third bit reaches the same head as the first two. All the letters were present in the starting row.",tape,"stream preloaded word");
entry("Glider","glider",396,[139],
  "A traveling pattern. In this example a four-cell marker re-forms as it passes each stored record.",
  "The marker controls a write at 392, a copy at 393 and an output at 396. Open the full scan for the next record.","QUAD_GLIDER","regeneration moving pulse");
entry("Writeback","writeback",33,[106,107],
  "Storing a computed value where it can be read by the next part of the circuit.",
  "A write at tick 22 is followed by a two-cell read at tick 33. The program uses that read in another test.","guide/storage","rewrite");
entry("Clock tile","reel",442,[-26,0],
  "One of two compatible 26-cell patterns in a fixed-head queue. A single distinguishing cell selects which label it carries.",
  "The marked sites are 26 cells apart. Each is the end of a tile, one carrying a flag and the other a bit.",tape,"HiddenTile hidden tile 26");
entry(["Holly","Three-bit register"],"holly",156,[4,6,7],
  "A stationary register with eight possible states. It can apply any function of its three bits and return to the same sites.",
  "Here three input switches load tape 101 as code 001. The next read at the same address is 69,537 ticks later.",
  "HIDDEN_TILE_HOLLY_HOME","three bit register arbitrary functions truth table");
entry(["Ivy","Two-bit register"],"wheel",0,[16860,16863],
  "A stationary two-bit register. A two-slot queue uses the register’s four packet states to carry a head and a waiting item.",
  "The first packet reads 10. The following map preserves the waiting zero and introduces a new zero.",
  "HIDDEN_TILE_IVY_FIFO","two bit register stationary storage");
entry(["Wheel","Two-slot queue"],"wheel",206750,[16860,16863],
  "A two-slot queue that repeatedly opens the same physical port for fresh data.",
  "The two bits now read 00. Compare a copy with the first arrival inverted. The waiting item stays in front and only the second bit changes.",
  "FORWARD_LOOM_WHEEL","queue stationary head repeated write xor admission");
entry("Admission pin","wheel",206739,[16863,16868],
  "A cell that supplies the next queue item. This queue uses an inverted bit and keeps the waiting item separate.",
  "The waiting zero is at 16,863. The high at 16,868 supplies another zero. Eleven ticks later the two-bit packet is back.",
  "FORWARD_LOOM_WHEEL_RUN","inverted pin active low write input");
entry(["Child","Reread bit"],"wheel:10/1",429575,[1733],
  "A later read of the bit from a writer. This one reads the bit admitted two turns earlier in a two-slot queue.",
  "An inverted first arrival changes this read to 1. The middle read stayed 0. Switch back to the ordinary input 10 to compare.",
  "FORWARD_LOOM_WHEEL_RUN","reread copy memory child newly written");
entry("Two pending pairs","pairfeed",88,[36,34],
  "Two generated pairs of 01 coexist behind one older zero.",
  "The flags read 11. Compare the 10 and 01 controls. They finish together but these sites still tell them apart.",
  "QUICK_STOP_PAIR_FEED","simultaneous storage Tandem queue FIFO write pair");

entry("Toggle","vote",66987,[1184],
  "A three-bit queue whose next admission can depend on all three stored bits.",
  "The first write here inverts a one. In this diagnostic copy a fault flips the zero just after this tick.",
  "HIDDEN_TILE_HOLLY_TOGGLE","admission write fault shift register feedback fifo");
entry("Rolling history","vote",69537,[4,6,7],
  "Three slots storing readings made on different turns. Earlier values survive long enough to check each new result.",
  "Invert the first site. Raw 011 means all three slots contain ones. Two came from before the inversion and one was damaged.",
  "HIDDEN_TILE_HOLLY_VOTE","sliding window redundancy noise resistant prediction");
entry("Stored operand","meter:101",71,[-7,-2],
  "A newly written symbol in the second position of a pair.",
  "After site 5 supplies zero, the receiver now reads 10 on two separated sites. Seven ticks later the zero becomes the head.",
  "WATCH_HEAD_CANAL_METER","pair temporary memory deposit tail bit");

entry("Return from storage","recall85",1468,[85],
  "A stored distinction that can travel back across a cleared region to a stationary reader.",
  "Both ordinary runs agree through site 84. Flip site 85 alone and the verdict changes. Later eastern differences remain untouched.",
  "FORWARD_LOOM_RECALL","causal intervention remote storage read cleared");

entry("Tail admission","station4",65416,[1918],
  "The cell that accepts a new bit before the queue comes back.",
  "The physical zero stands for a logical one. Jump to the returning head four turns later in Circuits.",
  "HIDDEN_TILE_HOLLY_FOUR_STATION",
  "shift ring slot FIFO stationary feedback");
entry("Reread after four turns","station4",342191,[2560],
  "An appended bit reaches the head again through three intermediate positions.",
  "The first write on 0100 appended one. This site now holds that one at the same address where earlier heads were read.",
  "HIDDEN_TILE_HOLLY_FOUR_STATION",
  "four returned write stationary");

entry("Simultaneous answers","atlas110",26,[14,-10],
  "Answers emitted at different times appear together on one physical row.",
  "Site 14 carries the earlier one. Site −10 holds the new zero. This pair is the update of the two middle positions of 0111.",
  "FORWARD_LOOM_ATLAS",
  "Rule 110 aligned checkpoint memory repeated east",
  26);

topic="queue";
entry("Queue","loopback",22,[22,23],
  "First-in, first-out storage. A read removes a symbol from the front, and a write adds symbols at the back.",
  "At tick 11 the queue consumes 1 and appends 11. At tick 22 the new pair is present at the same two sites.",fifo,"FIFO cyclic tag");
entry(["Triplet","Three-slot queue"],"triplet",22,[23,22,19],
  "Three fixed slots put an older item in front of a newly written pair. The head is always at site 23.",
  "On 010 the tape becomes 10 at tick 11. Now the slots read 001. The last original zero precedes the new 01.",
  "QUICK_STOP_TRIPLET","stationary queue fixed head fifo write behind a third bit",22);
entry("Write gate","triplet:011",11,[23,11,24],
  "A contact that decides whether to append. A high at the head and unequal values at 11 and 24 cause a write.",
  "The probes read 110. Open the simulator and flip site 24 in a copy. The tape at 11 stays the same and the alarm arrives 22 ticks earlier.",
  "QUICK_STOP_TRIPLET","triplet control pin append inhibit",11);
entry("Length flag","triplet",22,[12,14,21],
  "A signal that says which slots contain items. In this three-slot queue, three lows here mean all three slots are occupied.",
  "The probes read 000 at tick 22. Keeping the two low flags at 12 and 14 for arbitrarily many commands is impossible in this layout.",
  "QUICK_STOP_TRIPLET_LIMIT","third slot occupancy vacancy presence",22);
entry("Flag limit","triplet:LIMIT",66,[12,14],
  "A stress test of the two length flags without any queue data. They can pass six consecutive checks on this clock.",
  "At 0, 11, 22, 33, 44 and 55 the two flags are low. At the seventh trial they rise. No allowed tail can pass all seven checks.",
  "QUICK_STOP_TRIPLET_LIMIT","trial stationary clock capacity bound",66);
entry("Loopback","loopback",33,[18,21,22,23,24],
  "A two-slot queue with a fixed head, a real rewrite cycle and a local empty signal.",
  "Input 01 settles into 1 → 11 → 1. Try 10 in the player to empty it and break the clock.",fifo,"stationary head queue feedback");
entry(["Reel","Fixed-head queue"],"reel",442,[0,442],
  "A fixed-head queue of preloaded records. It accepts any finite input and shifts it past a series of read stations.",
  "At tick 442 the first head reads the second letter, 0. The second head rereads the first letter, 1. Appending a new item requires a different mechanism.",tape,"stationary FIFO clock strip");
entry("Head","loopback",11,[22],
  "The next queue item to consume. The read head is the location where that item is sampled.",
  "On this stationary queue site 22 changes from the first letter of 01 to the second letter, 1.",fifo,"front fixed stationary head");
entry("Tail","loopback",22,[23],
  "The end of the queue where a new item joins. Here the last item of a two-letter tape is encoded by one inverted bit.",
  "Site 23 is low. Invert it to read the second 1 in the freshly written pair.",fifo,"rear append back");
entry("Pop","loopback:10",11,[18,21,22],
  "Remove the first symbol. The next symbol, if present, becomes the new head.",
  "Input 10 loses the leading one. Sites 18 and 21 say one letter remains. Site 22 gives its value, zero.",fifo,"dequeue consume");
entry("Append","loopback",11,[21,22,24],
  "Add a word after all remaining symbols. In this table, the only nonempty word to add is 11.",
  "All three control cells read high. The next boundary at 22 will show the new pair.",fifo,"enqueue appendant write");
entry("Cyclic tag system","loopback",44,[18,21,22,23,24],
  "A queue plus a cycling list of words. Remove a bit, append the current word if the bit was 1, then advance the list. An empty queue halts.",
  "This example alternates the empty word and 11. The two starting bits decide whether the queue empties or cycles.",fifo,"CTS tag program table",44);
entry("Appendant","qflag",2,[41,42,43,44],
  "The word a cyclic tag instruction adds when it consumes a one.",
  "The header carries 0110 at tick 2. The queue writes its copy at different sites on tick 170.",flag,"rule table program");
entry("Empty marker","reel",2210,[-26,0],
  "A distinct record that means no data remains. The value zero alone cannot serve this purpose because it is also a data bit.",
  "The final flag and data pair is 01. One record later the same two sites show 00 for blank space.",tape,"end token EOF terminator exhaustion");
entry("Validity flag","reel",442,[-26],
  "A bit that distinguishes a real letter from a control record.",
  "Site −26 is high, so the zero at site 0 is a data bit. The key at sites 1–7 tells us when to check.",tape,"size data presence");
entry("NAND queue","queue",192,[0,24,48],
  "A fixed set of slots that shifts its contents and writes the NAND of the first two input bits into the last slot.",
  "Starting from 111, the three samples read 110 after one round. Follow the new zero through later rounds.","FEEDBACK","FIFO gate",72);
entry("Binary queue","qflag",182,[212,210,207],
  "An encoding of a cyclic tag tape using moving cells at changing spacings. The current construction can represent unbounded growth.",
  "After writing 0110, the first zero leaves. These three taps now hold 110. Their addresses change at the next step.",queue,"Compass Queue moving strobe tap");
entry("Singleton","qreturn",1285,span(83,7),
  "A queue holding exactly one item. Consuming that item can create an empty tape.",
  "The relay at station 82 presents the local code 1100010. That local queue holds one final 1.","TEMPO_FIELD_CARRY_RONDO","local drain single");
entry("Marked command","qneedle",118,[155],
  "A chosen program slot reading a one. A mark can trigger a signal even when the program continues.",
  "The earlier read missed. The generated one reaches the selected slot at tick 118.","WATCH_HEAD_CANAL_NEEDLE","target mark trigger");
entry(["Chime","Four-bit signal sender"],"qflag",170,[201,200,198,195],
  "A 41-cell sender whose first instruction writes a four-bit signal into its queue.",
  "This is the genuine write. Try replacing any of the four bits at 170 to see why each matters to the later clock break.",flag,"Queue Sentry 0110");
entry(["Needle","First marked bit"],"qneedle",82,[124],
  "A clock that responds to the first marked one in a small queue, even after a failed visit.",
  "On input 10, a zero at the head misses the mark here. The queue returns to that slot with a one at tick 118.","WATCH_HEAD_CANAL_NEEDLE","stationary oscillator");
entry(["Siren","Persistent halt marker"],"siren",79873,[79848],
  "A compiler that reserves 0110 for a marked event. Once generated, every later logical tape contains adjacent ones.",
  "This example samples one encoded bit of a prepared word. Its address comes from a reader. The reserved word lives on the logical tape.","COMPASS_SIREN","delimiter flag output");
entry(["Bell","Marked-command gate"],"bell",65,[74],
  "A one-tick gate for a marked command. Its output is meaningful when sampled at genuine instruction starts.",
  "This early high occurs between commands. The same value also occurs at the real mark. The external reader distinguishes them.","COMPASS_BELL","false positive mark");
entry(["Queue Sentry","Queue output detector"],"qcanal",196,[371],
  "A family of experiments that connect a generated queue bit to a stationary detector.",
  "The generated low at 371 matters to the first 01 that will appear at sites 0 and 1.","WATCH_HEAD_CANAL","watch head sentry");
entry("Generated symbol","qduo",66,[93],
  "A letter written during the run, which a later instruction can consume.",
  "This program starts with a one. The zero now at site 93 was written by the program and is consumed by the next command.","COMPASS_BELL_SEVEN_SOUND_DUO","runtime write append");
entry("Draining queue","reel",2210,[-26,0],
  "The process of consuming a queue until it is empty. Here the only rule appends nothing.",
  "The 34-cell end record now appears. This example drains preloaded data.",tape,"dequeue exhaust");
entry(["Forge","Pair transmitter"],"forge",281,[-1424,-1418],
  "A sender with one or two read positions that writes a train of pairs. The receiver also uses at most two positions.",
  "Record 1 writes 01 here. The pair will reach sites −64 and −58 on tick 1641. Its one then causes an 11 write.",
  "FORWARD_LOOM_FORGE","stationary head cycling bounded position generated bit packet");
entry(["Forge Drive","Pair feedback"],"forge:010100",1971,span(64,9),
  "A generated pair selects a new output on the same orbit. On this input the ordinary 01 write repeats at later stations.",
  "The nine-site validity word reads 111010101. Later passes move farther east. This does not show unlimited feedback at the first station.",
  "FORWARD_LOOM_FORGE_DRIVE","repeated sweep record validity tag",51);
entry(["Beat","Two-stage queue write"],"tripwire",154,[224,220,219],
  "A moving cyclic tag program that appends 1 and then uses that generated item to write 100.",
  "Read the new word in the given site order. It travels toward the relay of the other queue on this same orbit.",
  "QUICK_STOP_TRIPWIRE","moving queue tripwire write");
entry("Second generation","forge",1699,[-1,0],
  "A later write caused by an item that the computation itself appended.",
  "The first pass on 01010 writes only 01 pairs. Now a generated one causes 11. That marked write leaves the tape live.",
  "FORWARD_LOOM_FORGE","marked command generated symbol",58);
entry(["Pair Feed","Independent pair writes"],"pairfeed",44,[30,34],
  "Two switches select two separate writes. The rule table alternates between ε and 01.",
  "The first pair is now present. At 88 both generated pairs are waiting. After 110 they pass through the head in order.",
  "QUICK_STOP_PAIR_FEED","Tandem queue enqueue append independently writable bits FIFO");

entry("Two-site head","cadence",3,[3,31],
  "A queue head that returns alternately to two absolute addresses.",
  "At tick 3 the clock is low and site 31 reads the first zero. Site 30 takes the next contact on tick 30.",
  "QUICK_STOP_CADENCE","stationary cycling stationary head clocked queue");
entry("Recurring pair","cadence:0100",91,[3,31],
  "An appended 01 that returns to the head. On the next high contact the one generates its replacement.",
  "Site 31 reads the first generated zero. Try 0101 to keep two such pairs in circulation indefinitely.",
  "QUICK_STOP_CADENCE_INPUTS","cycle reread fresh generation bounded memory");
entry(["Thirteen","13-tick queue"],"thirteen",2860,[0,1],
  "A stationary two-command queue whose lap lasts exactly 13 ticks.",
  "This 01 means write 10. A high at site 1 alone works with the right western clock. The next head is a generated zero.",
  "WATCH_HEAD_CANAL_METER_THIRTEEN","single bit queue stop contact station command");

entry("Resumed writer","recall85:0/0000111",1758,[1,2,3,4,5,6,7,8,9,10,11,12,13],
  "A station ready for new requests after a stored value has returned to select its phase.",
  "The 13 cells encode 1188, low bit first. The other choice gives 3690. Both accept arbitrary new groups.",
  "FORWARD_LOOM_REJOIN","rejoin seam second phase continuation writable feedback");

entry("Returning tag head","fourtag",208611,[2571],
  "A bit generated by one append returns to the same site and controls the next append.",
  "The cell stores the complement of the head. A raw zero here represents the second one written in 110. It directs the next write.",
  "HIDDEN_TILE_HOLLY_FOUR_TAG",
  "feedback stationary generated cyclic tag FIFO tape");
entry("Head contact","station4",64012,[2571],
  "A site where the outgoing head can choose the new tail.",
  "The waiting bits are 100. This turn inverts a zero head to store one at the back of the queue.",
  "HIDDEN_TILE_HOLLY_FOUR_STATION",
  "contact head conditional N four slots ring");

topic="logic";
entry("Logic gate","carrier",7,[1],
  "A local operation that turns input bits into an output bit.",
  "The same two starting bits give AND at tick 4 and NAND at 7. At tick 7 the output is at site 1.","guide/signals","logic primitive Boolean");
entry("Instruction","op:7",7,[-4,1],
  "A command that updates the working register. The two-bit computer has 16 instructions, one for each Boolean function of two inputs.",
  "Opcode 7 uses seven pulses. The inputs 11 give NAND output 0 in the second register cell.","REGISTER","opcode program command");
entry("Program tape","print",4,[-5,-4],
  "An encoding of instructions placed in the starting row. Their order determines which operations reach the register.",
  "The first two instructions finish by tick 4. The next pulse pair lies just west of the register. Open the simulator to watch all 56 instructions.","REGISTER","program header code sequence");
entry("Accumulator","unary",7,[-6],
  "A running result combined with each new input in turn.",
  "Seven updates fold eight input bits into a single XOR result. The sample travels one site west per tick.","ACCUMULATOR","parity fold");
entry("NAND chain","nand",19,[-11],
  "A sequence of NAND gates in which one result supplies the next input.",
  "The first NAND finished at 7. Another input was loaded and this second NAND finishes at 19.","guide/circuits","composition logic cascade");
entry("Toffoli gate","toffoli",2,[2,3,5],
  "A reversible three-bit gate. It flips the target only when both controls are one.",
  "The target starts at zero and the two controls at one. The highlighted sites now give 111. Both controls survive.","guide/circuits","controlled controlled not reversible");
entry("Counter","counter",7,[-4,1,22],
  "A sequence of physical states that represent successive integers or positions in a cycle.",
  "Read the three taps on the left-moving edge. The program labels each distinct pattern by its position in the cycle.","COUNTER","binary edge clock");
entry("Borrow","borrow",48,[47],
  "The one bit carried from a lower digit to a higher digit when subtracting across a zero.",
  "This circuit reads the digit pair on tick 47. The next tick supplies the local result used by the subtraction.","guide/programs","subtract arithmetic");
entry("Finite-state machine","dfa",9270,[3169],
  "A computation that carries one of a fixed number of states from one input symbol to the next.",
  "In the four-state run on 00101, the third symbol takes the machine to state 1. The full player decodes the state at each visit.","guide/programs","automaton DFA regex finite state");
entry("Signed counter","signed",1152,[1132],
  "A register with an encoding for positive and negative counts as well as zero.",
  "Starting at −3, three increments bring the count to zero. The selected cell is part of the moving code. Open the program for the full readout.","guide/storage","integer count");
entry("Two-counter machine","counters",13899,[2],
  "A machine with two nonnegative counters and instructions for arithmetic and branching. This circuit handles one particular program.",
  "With initial counters 3 and 1, the fixed detector at site 2 reports at tick 13899. Its test is specific to the implemented program.","guide/universality","Minsky alarm two counter");
entry("Zero test","zero",3108,[3108],
  "A test of whether a count is zero. An encoded difference of zero can express equality.",
  "The input +− has equal numbers of the two signs. A packet tests the result and affects the timing of the return.","guide/timing","equality comparison");
for(const gate of GATES){
  const n=gate.pulses.length;
  entry(gate.name,"op:"+gate.hex,n,[3-n,8-n],gate.description,
    "Opcode "+gate.hex+" on input 11. Read A and B after "+n+(n===1?" tick.":" ticks.")+" Change either input in the instruction player.",
    "REGISTER","gate opcode "+gate.hex+" "+gate.formula);
}
entry("Majority transmitter","repetition:011",130,span(83,16),
  "At least two high input cells produce this same 16-bit message. Two lows keep the receiver quiet.",
  "No observer votes on the data cells. Rule 30 produces this packet before the remote receiver detects the missing high.",
  "WATCH_HEAD_CANAL_REPETITION","majority gate error correcting code fault tolerant noise");
entry("Write sum","pairfeed",88,[21,46],
  "A pair of cells stores the sum of the two write switches.",
  "Both writes give binary 10. The carry is at 21, the low bit at 46. The original flags remain accessible on this same row.",
  "QUICK_STOP_PAIR_FEED","binary add carry half adder independent switches");

entry("Prediction vote","vote",136514,[1188],
  "Majority after accounting for the instructions between each saved value and the current date.",
  "The stored bits were all high. The earlier inversion makes their three predictions 0, 0 and 1. Site 1188 gives zero.",
  "HIDDEN_TILE_HOLLY_VOTE","correct errors fault noise resistance code majority");
entry("Majority command","meter:101",52,[5],
  "A queue append selected by the majority of three literal copies in the initial row.",
  "101 contains the wrong middle copy of 111. The input to the third append still goes low. A second error reverses it.",
  "WATCH_HEAD_CANAL_METER_VOTE","Meter vote code disturbance noise correction");

entry("Bare clock vote","poll",0,[24,30,41],
  "A majority operation performed by three possible changes to a periodic clock.",
  "Input 110 toggles the first two cells. All three now read zero. The background resolves the vote and releases the queue.",
  "WATCH_HEAD_CANAL_POLL",
  "repetition majority fault protection Canal");

entry("Rule 110 window","scan110",15,[-3,-6,-9],
  "Three cells hold neighboring input bits for one update of Rule 110.",
  "Read from east to west. Sites −3, −6 and −9 now hold 100. The last two cells from the previous triple became the first two of this one.",
  "FORWARD_LOOM_BRAID_SCAN",
  "sliding window adjacent cells cellular automaton one generation",
  15);

entry("Rule 110 strip","strip110",12,[0,1,2],
  "Three adjacent logical cells evolve between fixed zero neighbors. Every six ticks all three results become the new inputs.",
  "The three data cells started at sites 8…10. After two updates they are at sites 0…2 and read 111. The whole eleven-cell packet regenerated.",
  "DOUBLE_RELAY_REEL_THREE","bounded clean return three cells");
entry("Rule 110 ring","ring110",10,span(6,4),
  "The first and last of four logical cells are neighbors. All sixteen initial words work with the same western background.",
  "At tick 10, the four highlighted sites read 1100. The local code decodes them as 0111. Five ticks later the entire packet has moved three sites west.",
  "DOUBLE_RELAY_REEL_FOUR","wraparound periodic circular boundary");
topic="control";
entry("Generated enable","bell110",17,span(-9,9),
  "A control bit produced on the same orbit as the data it acts on.",
  "Read eight zeros followed by a one. That last site, −1, controls the reply. Its high selects 001. A diagnostic flip changes the reply to 010.",
  "FORWARD_LOOM_BRAID_BELL110","ninth bit blank station pulse");
entry("Blank packet","bell110",56,span(-27,9),
  "A second copy of the same eight-cell receiver state with a new value on the control wire.",
  "All nine sites are now zero. The receiver still sees the same command, but the low at −19 selects 010 instead of 001.",
  "FORWARD_LOOM_BRAID_BELL110","generated enable second arrival",39);
entry("Selector","deck",11,[2],
  "A control that chooses one of two possible values or actions.",
  "Two candidate bits and an address arrive first. The selected value is read at site 2 three ticks after that meeting.","guide/memory","multiplexer mux choice");
entry("Branch","fork",44,[-6],
  "A decision that changes which path the computation follows.",
  "The branch bit comes from the preceding gate. Change the input and see how a later register travels in the other direction.","guide/circuits","fork direction route");
entry("Router","router",34,[-17,-16,-15],
  "A circuit that sends data along a selected path.",
  "A control word selects successive transfers. Inspect the three cells at this stop, then compare the previous and next stops.","guide/circuits","route switch");
entry("Switch","qport:2/1",0,[1085],
  "A cell whose value selects between two different later behaviors.",
  "This single input bit decides whether a clock more than a thousand sites away will break. Compare 2/1 and 2/0.",port,"one bit control");
entry("Rule pin","loopback",11,[24],
  "An input cell that helps decide which write operation will happen.",
  "Site 24 is high. In the simulator flip only the rule pin. The tape still reads 1, but the pair is no longer appended.",fifo,"selector control program");
entry("Scanner","scanner",953,[296],
  "A moving or recurring process that inspects a sequence of records.",
  "At the first visit a gate produces the bit at 296. The same circuit later comes back to its read area.","guide/storage","scan repeat");
entry("Address","address",8192,[8192],
  "The location of a value in a physical storage scheme. Some circuits compute where the next read should occur.",
  "Follow the write on the right-moving path. The full example shows how the address controls the later read.","ADDRESSING","lookup memory address");
entry("Command boundary","loopback",22,[-2,-1,0],
  "The instant one logical step has finished and the next state is available.",
  "At this return of 001 the new tape is 11. In between, the same cells need not encode a tape at all.",fifo,"checkpoint launch control");
entry("Input switch","holly",0,[72,73,78],
  "A single site chosen at initialization. In this layout only three such cells encode the input.",
  "Compare 101 with 111. Site 73 is the only difference anywhere on the two initial rows. That one change decides whether the queue empties.",
  "HIDDEN_TILE_HOLLY_SWITCH","literal pins free independent input bits");
entry("Exit branch","tripwire",924,[21,24,25],
  "An alternative write that takes the stationary queue out of its repeating loop.",
  "After 42 laps these three zeros select 10. Change the earlier delivery and the queue writes 11 for four more laps.",
  "QUICK_STOP_TRIPWIRE","tripwire decision selector stop command");
entry("Write enable","pairfeed",66,[21,35,38],
  "The write is enabled when sites 21 and 35 agree. Site 38 gives the second input here.",
  "The head is a one. The selected rule appends 01. With the second input switched off, the same step only removes the head.",
  "QUICK_STOP_PAIR_FEED","selector delivery queue two independent writes");

entry("Independent write selectors","cadence",0,[35,43],
  "Two literal cells that choose between no new pair, a single 01 and two recurring pairs.",
  "Both are high. The first arrives at the head on tick 30, the second on tick 74. Either can be cleared independently.",
  "QUICK_STOP_CADENCE_INPUTS","switch admission input queue control");
entry("Operand veto","meter:101/C",52,[5],
  "A one-cell diagnostic that cancels an otherwise successful release.",
  "Site 5 is low on this sample. Immediately after it, the diagnostic copy forces it high. The ordinary run would have produced a double low.",
  "WATCH_HEAD_CANAL_METER_VOTE","override single flip test control causal");

entry("Priority veto","poll:100011",0,[24,30,41],
  "The first altered address decides whether following signals can get through.",
  "One nearer flip blocks two farther flips. Leave these three positions at their original values and the remote pair succeeds.",
  "WATCH_HEAD_CANAL_POLL",
  "poll first earlier noise");

topic="read";
entry("Physical alarm","loopback:10",43,[3],
  "A fixed local observation that the evolution itself produces. Its meaning depends on the program and proof.",
  "For this two-slot program the first 11101 down site 3 means the queue emptied 21 ticks earlier. On continuing runs it never appears.",fifo,"intrinsic halt detector oscillator",43);
entry("External reader","qreader",2304,[2284],
  "Outside logic that locates and interprets operations on the evolving row. It need not change any cells.",
  "The reader uses a growing count to tell a real command from intermediate activity. At this tick it identifies a pop at site 2284.","ONE_COUNTER","observer interpreter decode unbounded");
entry("Detector","qreturn",1556,[-3,-2,-1,0],
  "A specified test on a fixed group of cells. A detector can be checked on every tick without tracking a moving queue.",
  "The four cells read 0010 at the first clock break. The same event is visible as three successive zeros at site 0.",port,"spatial alarm pattern fixed");
entry("Vertical pattern","qreturn",1556,[0],
  "A sequence of readings at the same site over consecutive ticks.",
  "Read down the highlighted column. Site 0 gives 000 on ticks 1554, 1555 and 1556 for the first time.",port,"column temporal local time history trace");
entry("Spatial pattern","loopback:10",43,span(0,5),
  "A sequence of neighboring bits read on one row.",
  "The five cells read 11011 from left to right on the exact tick when the vertical alarm reports at site 3.",fifo,"horizontal word row");
entry("Tap","qflag",182,[212,210,207],
  "A cell selected for reading. Multiple taps can be nonadjacent and have a logical order different from their spatial order.",
  "Read in the order 212, 210, 207. The three taps give 110 at this command boundary.",flag,"probe pin sample");
entry("Marker","qflag",112,[143,142,140,137],
  "A pattern intended to identify an event. A marker needs context if the same bits can occur early.",
  "These four taps already read 0110. The real write is still 58 ticks away.",flag,"false alarm alias false positive");
entry("Diagnostic copy","loopback:01/23",33,[22],
  "A comparison run with one or more recorded changes. It tests which cells matter to a future reading.",
  "Just after tick 22, this copy flips only site 23. The next head reads 0, and the queue will empty. The original run continues forever.",fifo,"edit flip intervention causation",10);
entry("Halt detector","qduo",714,[0],
  "A local alarm proved to occur exactly on halting inputs to the specified computation.",
  "For this small program the queue empties at 114. Three lows at site 0 end at 714. Input 11 keeps running and stays quiet.","COMPASS_BELL_SEVEN_SOUND_DUO","exhaustion stationary intrinsic halt signal");
entry("Quiet run","qduo:11",714,[-3,-2,-1,0],
  "A trajectory on which the designated alarm never occurs. This claim needs an infinite-time argument.",
  "The observed clock still has its high on tick 714. The proof shows it will keep its rhythm indefinitely.","COMPASS_BELL_SEVEN_SOUND_DUO","negative branch forever silent");
entry("Trace","loopback:10",43,[3],
  "The successive values read from a site or region as time passes.",
  "Read the column at site 3. It repeats its eleven-tick phrase until the expected zero at 43 becomes a one.",fifo,"time column observation",43);
entry("Vertical alarm","holly",227811,[-850],
  "One fixed word of successive readings down the same column. A match needs no command number or clock phase.",
  "This sample finishes the first 18,080-bit match on input 101. The preview shows its last 33 ticks. The simulator tests every complete window.",
  "HIDDEN_TILE_HOLLY_SIX","time pattern local detector phase free halt empty");
entry(["Holly gate","Missing-pulse gate"],"holly",210057,[-851,-850,-849],
  "Three adjacent cells that determine whether the next high is missing at site −850.",
  "Read 101. The two high neighbors cancel at the next tick. In the live run these cells read 100 and the high arrives.",
  "HIDDEN_TILE_HOLLY_SWITCH","clock break physical empty control");
entry("Silent set","repetition:001",217,span(83,11),
  "A set of 11-cell words that block all future transmissions.",
  "The last copy is damaged. The sender still reaches the quiet set. Every possible continuation to the east leaves the receiver silent.",
  "WATCH_HEAD_CANAL_REPETITION","noise correction lock rejection invariant quiet control");

entry("Failed correction","vote:1/HHH/110",206051,[1188],
  "Two consecutive write faults can defeat a code designed to tolerate one in any three.",
  "The program should hold a one. The third output goes low after both earlier writes were damaged.",
  "HIDDEN_TILE_HOLLY_VOTE","two errors noise protection limit");
entry(["Cadence alarm","Phase clock alarm"],"cadence:0000",120,[3],
  "Five consecutive readings at one site announce an empty tag tape.",
  "Watch 11101 end on tick 120. Flipping one head reading in the diagnostic run 0000/X keeps the clock periodic forever.",
  "QUICK_STOP_CADENCE_INPUTS","detector silence branch heartbeat oscillator");
entry("Marked issue","recall85:1/0000111",1858,[3,4],
  "The specific append chosen as the signal for a given source program.",
  "The resumed writer issues 11 on the first occupied group of this suffix. A double low at site 0 completes on the next tick. The tape can still contain data.",
  "FORWARD_LOOM_REJOIN","alarm mark 11 read instruction distinction");

entry(["Rivet alarm","Failed comparison alarm"],"rivet",649,[-3,-2,0],
  "Three simultaneous lows at fixed sites announce the first failed test in a clock that checks two cells.",
  "The fourth cell at −1 can be either color. Compare the two inputs that differ only at 165.",
  "COMPASS_BELL_SEVEN_SOUND_RIVET_FREE",
  "Bell oscillator low detector");

entry("Rule 110 emission","scan110",11,[-1],
  "One physical Rule 30 cell holds the result of a Rule 110 operation.",
  "The original triple 010 makes this bit high. After fifteen more ticks, the next answer appears nine sites west.",
  "FORWARD_LOOM_BRAID_SCAN",
  "scan generation output",
  11);
entry("Center-out scan","fold110",56,[-28],
  "A way to serialize both halves of an infinite row by alternating between them.",
  "The first answer came from the center. This is the next answer, one site left in the logical row. Its physical location is 27 sites west.",
  "FORWARD_LOOM_BRAID_SCAN_FOLD",
  "folded two sided Rule 110 integer positions",
  50);
entry("Active-low output","twice110",33,[-10],
  "A zero at a physical cell encodes a logical one.",
  "Look at site −10. On tick 26 its zero gives a one for generation one. On tick 33 another zero gives a one for generation two.",
  "FORWARD_LOOM_BRAID_DUPLEX",
  "Rule 110 second generation inverse encoding",
  24);
entry("Paired generations","fold2",57,[-28],
  "A single site gives the first and second updates of one logical position.",
  "At site −28 the physical bit is one on tick 50 and zero on tick 57. Inverting both gives first a zero and then a one at logical position 0.",
  "FORWARD_LOOM_BRAID_DUPLEX_FOLD",
  "Rule 110 two rows orbit fixed depth",
  35);

entry("Moving alarm","bell110",22,[-6],
  "A new column starts a six-tick test every tick. Each individual test stays in its own column.",
  "At site −6, ticks 17 through 22 are all low. The event indicates a phase change in a repeating four-state loop.",
  "FORWARD_LOOM_BRAID_BELL110","local vertical six zeros moving path",12);
entry("Pulse marker","pulse110",96,[-45],
  "A seven-tick vertical pattern reports that an enabled gate met a blank packet.",
  "Read 0000010 at site −45 from tick 90 through tick 96. This completes twelve ticks before the missing high at 108.",
  "FORWARD_LOOM_BRAID_PULSE110","phase marker Rule 110 oscillator heartbeat",15);
topic="space";
entry("Site","loopback",11,[22],
  "One cell address on the infinite line. We choose site 0 as a reference. Negative sites lie west and positive sites east.",
  "The highlighted site is 22. Its value changes while its address stays fixed. It is the read head at command boundaries.",fifo,"coordinate index column");
entry("Neighbor","carrier",4,[3,4,5],
  "One of the two cells immediately beside a site. The next center value depends on the left, center and right bits together.",
  "Step from tick 3 to 4. The three cells at 3, 4 and 5 determine the new value at 4.","guide/signals","local rule XOR OR");
entry("Row","qflag",0,span(33,10),
  "The whole line of cells at one tick. A view shows a finite piece of that line.",
  "At startup, the input at 33 and the program near 39 already share one row. The simulator advances every site together.",flag,"configuration space time");
entry("Tick","op:6",1,[2,7],
  "One simultaneous Rule 30 update of the whole row. A logical instruction may need more than one tick.",
  "XOR is a one-tick instruction in this register. Input 11 gives output bit 0 at site 7.","REGISTER","step update");
entry("Orbit","loopback",66,[18,21,22,23,24],
  "All rows obtained by repeatedly applying Rule 30 to one starting row.",
  "Six commands share one uninterrupted run. The register changes with no outside write between ticks.",fifo,"trajectory autonomous unedited spacetime",66);
entry("Seed","qflag",0,[33,39,40,41,42],
  "The initial row. The encoded input and program are chosen here, before Rule 30 starts.",
  "Site 33 is high. The other four sites carry program data. Compare the original with the low-input copy.",flag,"initial condition patch installation");
entry("Periodic background","qreturn",39,[0,41],
  "An endlessly repeated pattern outside the finite input patch.",
  "These two sites belong to the same western medium. The repeating pattern lets a stationary receiver keep time.",strip,"ether exterior wall",39);
entry("Light cone","carrier",7,[1],
  "The set of cells that can affect an observation. In one tick an influence can move at most one site left or right.",
  "Only sites −6 through 8 of row zero can affect site 1 at tick 7. The two input bits fall in that interval.","guide/signals","causal cone speed");
entry("Ray","toffoli",12,[12,13,15],
  "A line of sample positions that moves by the same amount each tick.",
  "At tick t, the target is at site t. The other bits are at t+1 and t+3. Rewind and follow their diagonal motion.","guide/signals","diagonal moving frame tap");
entry("Finite patch","loopback",0,[18,21,22,23,24],
  "The part of the initial row we install between the two repeating backgrounds.",
  "All seven tapes use the same 40-site interval from −4 through 35. These five cells hold the initial tape and its controls.",fifo,"seed input");
entry("Header","qflag",2,[41,42,43,44],
  "Program data stored alongside the input so that particular cells encode the instruction table.",
  "The word 0110 is already in the moving header. Its later appearance at the four queue taps is a separate event.",flag,"program word rule");
entry("Fixed input board","plane:1010",0,[81,24,89,32],
  "An encoding that changes only one initial cell per input bit, leaving all support cells fixed.",
  "Read A, B, C, D in the listed order. A and C are high. Only B and D select writes, so this input eventually empties.",
  "QUICK_STOP_CADENCE_PLANE","four bits independent support literal pins");

topic="queue";
entry("Drain packet","drain",226,span(17,6),
  "A copy of the signal sent after this two-rule cyclic tag queue runs out.",
  "At 226 the six sites show 111101. On the next tick the middle four clear, out of phase. A second copy 46 ticks later gets through.","COMPASS_QUEUE_FLARE_RESEND_DRAIN","halt retry exhaustion 010");
entry("Third arrival","miss2",702,[3,6,18,19],
  "A new data low reaches a port that already missed two qualified contacts.",
  "The first two lows at ticks 9 and 20 met a high gate. This time all four sites are low. The stationary oscillator breaks 30 ticks later.","COMPASS_QUEUE_FLARE_RESEND_LIMIT","clock gate port missed data");
entry("Regenerated flag","flaglink",20134,span(9,4),
  "A four-bit word written at moving sites and later visible at a fixed port.",
  "At the second contact read 0110 across sites 9 through 12. In the circuit, cut any copy cell at tick 2,878 and check the alarm again.","FORWARD_LOOM_BRAID_BELL110_LINK","0110 selector daughter");
entry("Repeated empty signal","repeater",172018,span(4,4),
  "Four physical cells signal an empty tape at every return, including returns when nobody listens.",
  "The same 0110 appeared at 86,009 with the receiver closed. This time the receiver opens. Check for a lost high in the circuit.","FORWARD_LOOM_RETRY","Bobbin retry open gate missed 0110");
entry(["Dyad","Two-record detector"],"dyad",7515,span(749,15),
  "One fixed row window can report a high for either of two regenerated records.",
  "Look for the same fifteen bits that appeared at 966. Both new records are high on input 00. Neither is high on 11.","WATCH_HEAD_CANAL_DYAD","two bits regenerated alarm NAND");
topic="memory";
entry("Four input pins","bitqueue",0,[1954,1955,1958,1961],
  "Four initial sites can be set independently without changing any other cell in the infinite row.",
  "0110 comes back as four literal bits at tick 5,377. The same four input sites also feed the NAND program.","HIDDEN_TILE_HOLLY_APEX_SOCKET","Bobbin register load socket");
entry(["Bobbin record","Five-bit Boolean record"],"bitqueue",40761,[-518,-458,-361,-365,-532],
  "One Boolean value encoded as a five-symbol block in a cyclic tag system. X is 01000 and Y is 00100.",
  "Read the four records in queue order and then the complement of the new head. One five-pop turn changed 0110 to 1101.","HIDDEN_TILE_HOLLY_APEX_BANK","XY FIFO complement rotate write");
topic="logic";
entry("NAND cascade","nandpair",86793,[-518,-458,-361,-365],
  "A gate uses the written answer of an earlier gate as one of its operands.",
  "With both inputs high, the first NAND returns 0 and the second returns 1. Read 1101 to see both inputs and both results.","HIDDEN_TILE_HOLLY_APEX_BANK","two gates composition feedback");
