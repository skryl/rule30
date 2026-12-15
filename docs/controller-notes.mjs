import {haltTitles,haltNotes,haltTimeline} from "./halt-notes.mjs";
import {flowLesson} from "./flow-view.mjs";
import {GATES} from "./engine.mjs";

export const controllerTitles={
  ...haltTitles,
  stopcell:["A halt signal at just one site","Two runs differ at site 183. Site 0 reports the choice hundreds of ticks later. Watch for 10, any nine bits, then 0.",
    "Change the input bit to 1 and compare the last twelve readings. The detector checks every tick."],
  siren:["Hear a reserved word","A program can write 0110 when it halts. Compare this flag with ordinary outputs. A reader waits for the first clear band, then listens to one cell.",
    "Try 0110, 0000, 1000 or − for empty. Each choice selects a different time on the same small storage example."],
  bell:["A new one fires the gate","A program writes a one. The next instruction reads it. Three adjacent cells produce the marked result in a single tick.",
    "Choose 1 to follow the new one, 0 to empty the tape or − to start empty. Compare the two identical triples on input 1."],
  qcontact:["Listen at two fixed sites","A traveling reader carries one bit back from a queue. Watch sites 0 and 1 for the first 01. The simulator checks every tick.",
    "Enter 0 for an emptying queue or 1 for a repeated append. Flip the captured bit to test its influence."],
  tagmark:["The same pulse can mean two things","Watch one moving cell. Both tapes give a one at tick 4,704. Only on tape 001 does that tick start a marked instruction.",
    "Compare 001 and 000 at ticks 32 and 4,704. These two runs need no edits. The external reader decides which pulses count."],
  tagqueue:["A queue on one Rule 30 run","A cyclic tag program takes one bit off the front. On a one, it also copies the current program entry to the back. An external observer finds each new step by comparing moving strips of cells.",
    "Enter one or two tape bits. Compare tape 1 under programs 1, 0 and 1, 1. For a surviving zero, try tape 10 with program 0, empty."],
  tide:["Two distant bits choose the new edge","A growing word meets two input bits. They can leave its width unchanged or shorten it by one or two. Watch site zero for its first pulse.",
    "Try both remote bits with 1/1101, then change the tail to 0101. The index can be 0 through 32 and the tail can have 1 to 12 bits."],
  walk:["One step through two banks","Every 24 ticks one amount grows or shrinks by one. A write at tick 2 affects which of two cells changes at tick 144. The same walk eventually visits every pair of amounts.",
    "Choose block 0 through 7. Flip the write and compare the low records at ticks 120 and 144."],
  slots:["A scan finds the first free slot","The first unused slot sets the length of a countdown. The next scan reads the write and continues to a higher address.",
    "Enter a reservation number from 0 through 15. Compare 0 and 2. Watch slot one at ticks 50 and 141."],
  reclaim:["The next scan reads a release","A write frees a record. The next scan reads the same record and uses it again. Every positive slot is freed and filled infinitely often.",
    "Choose reservations from 0 through 15. Start with 1. Flip the release at tick 50 and inspect the scan at 141."],
  threegate:["A distant bit changes the answer","Every 14 ticks the previous answer R and two cells S and T supply the next gate. Only 101 gives zero. Change one distant input and watch T carry the difference.",
    "Try 101/256 with each remote bit. For a longer run try 101/16384. The distance can be any power of two from 64 to 16,384. Enter any three bits to try the first gate."],
  equity:["Which amount grows next?","A comparison of U and V selects the next write. A larger U increases V by one. A tie starts a gate that increases U by one or two. The same test reads the changed pair.",
    "Start with 1/0. Compare commands 01 and 00 at tick 3,912. Enter any U/V with 0 ≤ V ≤ U ≤ 6."],
  sweepread:["The fourth command uses the first write","A scan compares neighboring records until two agree. One result comes back as an operand three commands later and decides which record to change.",
    "Compare 1/2 and 5/6. Watch the write at tick 15,904 and its return at 31,776. Flip the write to see the effect on the XOR at 33,312."],
  tritloop:["Division changes the next instruction","One operation moves a base-three digit from X to Y. A physical cell then distinguishes the two branches. One decreases Y. The other increases X and reloads Y.",
    "Compare 0/2 with 2/2. Select the test at tick 12,512. A diagnostic change at the first return reverses this test."],
  renew:["The balances keep growing during a test","One amount increases every eight ticks. A comparison of the first changed pair travels to a separate writer. In the meantime both amounts keep growing.",
    "Try 129/130. Change which amount goes first. Then set U to 257 and check whether the parity alone decides equality."],
  balances:["Compare the numbers after a write","The first comparison changes one of two balances. A second comparison reads both updated amounts and controls a final write.",
    "Try 3/2/6/5 and 3/4/6/5. B has the same parity in both. To test the new B bit, choose B on a tie with the first input."],
  gray:["A bit chooses the next digit","Every command changes one bit in one of two growing words. On its next visit that bit tells a scan of the other word whether to stop or keep going.",
    "Enter X/Y with each number from 0 through 3. Try 0/0 and 1/1. Flip the first write and compare the stop bit at its return."],
  deck:["Read both bits after a reset","A station chooses one record and clears its register. Two identical probes recover the skipped record and then test the selected one. The answer chooses a distant bit.",
    "Enter a pair, up to eight test bits and another pair. Compare 10/111/01 with 10/101/01, then change the initial address."],
  listen:["One moving cell reveals a word","Watch a single receiver while the register runs. Each change or repeat rules out more possible words. The source returns intact after a full cycle.",
    "Enter two to eight bits. Switch the initial receiver bit Z. The trace complements but the same digits emerge at the same times."],
  writeback:["Does the controller reset twice?","Two cells feed a NAND gate. The controller writes a bit and resets. That new memory cell decides whether the next reset succeeds.",
    "Try 10, then 11. Select the write at 113 or the gate at 109 and use Flip one cell to compare the next step."],
  twowrites:["Write one record and read the other","Every 32 ticks one record changes and its neighbor stays put. The next sweep reads the bit just written and adds it to W by XOR.",
    "Enter A Y Z W as four bits. Try 1000, then 0000. A chooses the first destination and alternates after every write."],
  routed:["Which record will the gate change?","Two command cells compute a NAND. It selects one record to change. The next sweep uses that change, restores both records and updates an accumulator.",
    "Enter AB/YZ. Compare 11/01 and 10/01. Step through the write at tick 2,048 and the read at 2,063."],
  glider:["Send a pulse through stored bits","Two inputs compute an enable. At every record, a moving pulse controls a write and a copy. The report is the old bit AND the enable.",
    "Enter two trigger bits, a slash and one to eight data bits. Compare 11/1010 with 10/1010."],
  seam:["Write into the next record","A pulse updates a command. A copy of the result crosses into an independent target and decides whether to change it. The next tick reads the write with NOR.",
    "Enter two trigger bits, a slash and one to four triples. Try 11/010100. Change the first triple to 000 to delay the second write."],
  duplex:["Count in either direction","One bit selects up or down. The counter moves by one every 310 ticks. The same eleven fixed sites signal zero in either direction.",
    "Enter a count from −4 to 4. Try −3 going up, then switch to down. The observer checks every tick, including tick zero."],
  fourkey:["Program four reversible bits","Choose one of 32,768 programs. Every 512 ticks the four data cells update and all 48 program cells return, 512 sites farther right.",
    "Enter a hex key from 0000 to 7FFF. Try 4111 with DBAC = 1000 for a 16-state cycle. Key 0000 leaves the input unchanged."],
  carryscan:["Read the bit that a carry wrote","Start with one live cell. A moving scan crosses a storage path, writes the opposite bit and reads it back on its next visit.",
    "Choose digit 0 through 12. For digit 3, compare ticks 11, 12 and 16. The raw bit can change between the write and the next read."],
  walltest:["Was the initial counter positive?","Watch seven fixed cells while the register moves away. The first word outside a set of eight signals that the starting count was positive.",
    "Set Y from 0 through 32. Try 0, 4, 8 and 16. The counter continues growing in all four runs."],
  shuttle:["A stored decision selects a read","Follow one bit from home to storage and back. It chooses which of two inputs can affect the next answer. The answer then becomes the next stored bit.",
    "Try 0010. Flip the record at site 43 after tick 1,393 in a diagnostic copy. Watch the first writable read switch from B to A."],
  rayread:["Read beyond matching registers","Two visits can match for 156 cells and still produce opposite decisions. Switch visits to compare the same stage of the read, even when the ticks differ.",
    "Choose 1/3, 0/2 or 2/4. Select Scan and switch visits to see the first difference the reader can use. Each pair has its own reader."],
  ribbon:["A distant bit controls a gate","A remote input B controls whether A toggles the target C. Two saved bits can return beside the answer and use it one tick later.",
    "Enter CAB. Try 111 for the bare gate, 111/10 to keep two bits, or 111/10/1 to use the opposite polarity of B. Flip B to trace its effect."],
  mxprogram:["Program a stationary register","Sample computes NOR with a new bit. Emit reports the register and inverts it. Clear sets it to zero. Each instruction takes 54 ticks.",
    "Enter up to 12 letters S, E or C followed by / and three bits. Try SECESE/110. Select an E pulse to read the five-cell detector."],
  mxloop:["Remember the first positive sample","A sample and an emission repeat every 108 ticks. Once a one reaches the latch, every later cycle reports 00001 at the same five sites.",
    "Enter three bits for the initial state and the first two samples. Try 110. Flip the first NOR result and compare the next emission."],
  mxalarm:["When does the alarm start?","Choose one of thirty first reports. Changing one initial cell can move the first 00001 earlier. Once it appears it repeats every 108 ticks.",
    "Enter a slot from 0 to 29. Compare 29 and 28 to see what changes when site 911 starts with a one."],
  cascade:["Four answers come back","Watch a gate write an answer into cells that started blank. After a reset the machine reads that answer and uses it to compute a new one. Follow the chain through four returns.",
    "Try 11. Pick Write, Read or Gate in any column. Flip the first record and compare all four reads and the report at tick 78,336."],
  quadpair:["Two records drive five gates","After two resets, both input bits survive at sites that were blank. One gate combines them five times. Each later operation uses its predecessor’s answer.",
    "Enter two bits. Try 11 and flip the record at site 1,081. Select a gate to see which operand has returned to site 7."],
  quadrecall:["A bit survives a reset","An instruction writes the input and the next one sets the flag to one. Twelve identical reads pass before the old bit returns in complemented form.",
    "Set the input to 1. At tick 544, try flipping just the record at site 537. Compare the answer at 3,816."],
  quadlag:["How long before a record matters?","At tick 4,080 forty sites in newly occupied space each hold one. Clearing exactly one of them changes a later read. The chosen location sets the delay.",
    "Choose an index from 0 through 39, then flip one cell. Compare the first changed read with the next detector pulse."],
  quadops:["Program the same gate every 272 ticks","Each digit selects a function of P, the previous answer, and D, the bit at site 7. The eight commands are clear, erase, AND, keep, invert, NAND, imply and set.",
    "Enter up to 16 digits from 0 to 7, then / and a decimal data word. Pick an initial flag. Two passes show how the register changes."],
  vault:["Reset both registers and recover the bit","At every boundary the two registers and all 42 cells around them return to the same pattern. A bit called H survives outside it. The next instruction reads H and writes its replacement.",
    "Start with H = 0 and command 01. Compare the second stored result with and without flipping the AND at tick 972. Try 21/00 to add a delay."],
  speednand:["Count down to the next NAND","Two bits set how fast a sequence of blocks disappears. The blocks left at the deadline decide which bit the next stage receives.",
    "Use one to three commands separated by /. The first digit counts 5–9 blocks. The second digit is the command bit. Try 51/60."],
  sampler:["A NOR gate that keeps sampling","Sites 7 and 9 agree at the start of each round. Site 10 supplies a second operand. The answer returns to the same pair 54 ticks later.",
    "Enter the initial state and two operand bits. Try 110. Flip the first answer and watch the second answer change while its other input stays zero."],
  cues:["Wait for the next NAND","Look for either of two eight-cell patterns. Each marks a gate input. The next pattern marks its answer, with a different delay for each input pair.",
    "Try 00, 01, 10 and 11. Step from the first cue to the second. Watch site 8 and compare the number of ticks."],
  journey:["A round trip to a programmed gate","A bit leaves site 149, reaches a gate at a distance chosen before launch, then returns to the same cell. A second instruction can start immediately.",
    "Choose a distance digit from 0 to 5 and an action. S copies, I inverts, 0 and 1 overwrite. Try 0I/1S or 4S/1I/00."],
  lasting:["One initial bit stays visible","Two starting rows differ only at site 202. Every twelve consecutive samples include both a copy of that initial bit and its complement. The guarantee lasts forever.",
    "Choose 12–99 samples. Switch the input bit to compare the same site and time on the other orbit."],
  dfa:["Find 101 in a binary word","A four-state machine follows the input one letter at a time. States 1 and 2 remember a trailing 1 or 10. State 3 remembers a match. The final step asks whether the word contains 101.",
    "Enter 1–10 bits. Try 00101 and 00100 from state 0. To program your own machine enter the 0 table, 1 table, hexadecimal acceptance mask and word, as in 0203/1133/8/00101."],
  duetgates:["Two gates write at once","Both gates read the same pair of cells. They write both inputs of the next step. Program an arbitrary pair of Boolean functions at each step.",
    "Use up to seven pairs of hex opcodes separated by /. The first pair 86 writes AND into q and XOR into r. Change 86 to 76 to replace AND with NAND."],
  duetloop:["Reuse two bits forever","With 3A, the next q is the opposite of r and the next r is the old q. The initial state 2 returns after four rounds. One initial row keeps the loop running.",
    "Use up to three pairs of hexadecimal opcodes. For the single-cell diagnostic, run 3A from state 2. Flip the high cell at tick 150 and watch the change cycle through the pair."],
  duetwatch:["Bring an answer to a fixed detector","A moving pair returns its low bit to site 2. The detector always watches the same two neighbors. From state 2, flipping site 6,672 changes permanent silence into a report.",
    "Enter two hexadecimal gates. Try 3A from state 2, run to the end, then flip one cell. Compare the report at tick 16,721."],
  gatepair:["Two gates at the same site","Choose any pair of opcodes. The first gate computes X from A and B. The second uses that result and a fresh bit C.",
    "Enter two hexadecimal digits. In 77 with ABC = 111, flip site 296 after tick 6,221. The new input stays at one and the second NAND changes from one to zero."],
  writegate:["Write two inputs, then compute","Choose any Boolean instruction. The machine writes A and B to site 296 on successive passes. It computes the gate at that site two passes after A.",
    "Use any hexadecimal digit. Try 7 for NAND and AB = 11. Flip only the first write to see how the answer changes."],
  write:["Program the stationary scanner","Four commands share a counter and a growing data word. Write zero or one, sample the word or invert the sample. Every command returns to the same station.",
    "Use a decimal starting word, a slash and 1–8 commands from 0, 1, S and I. Try 17/11S, then change the last command to I."],
  scanner:["Choose the next twelve outputs","Request any sequence of up to twelve bits. The simulator finds a starting word, then reads the changing row at site 296.",
    "Type 1–12 bits or tap the Target row. The first reading is at tick 953. Subsequent readings are 2,634 ticks apart. Each bit loads the counter below it."],
  scanraw:["Change the next read","One counter returns to the same sites forever. Its three inputs come from the changing row. Flip the first result and watch the next gate.",
    "Use input 0 through 262143 and 2–12 passes. Try 0/3, then flip site 296 immediately after tick 953. Compare the three operands at tick 3,584."],
  fourpass:["Subtract four times","A binary word counts down on its original digits. A write on the second digit helps decide when all higher digits get the borrow.",
    "Enter 2–12 binary digits. With 000011 the last subtraction wraps zero to 111111. Flip the second digit at tick 108 to change the timing."],
  twopass:["Subtract twice","A single set of moving cells shows three words. The same digits hold the input and the results of two subtractions.",
    "Enter 1–12 binary digits. Try 000001. After the first subtraction every bit is zero. The second subtraction leaves all ones."],
  stagger:["A countdown chooses a digit","One bit decides when to remove a block and which digit reaches a later NAND accumulator. A two-bit register changes during the countdown.",
    "Try 8 with ABC = 110. Flip the marker at tick 300. Use 6–36 blocks, optionally followed by a program like /1?0-1?."],
  rate:["A gate sets the countdown speed","An AND sets how fast blocks disappear. A receiver opens at a fixed tick, reads whether any blocks remain and uses that result in NAND.",
    "Try 10/1? with AB = 01 or 11. Flip the computed AND at tick 27. Set 7–36 blocks and up to eight commands using 0, 1, − and ?."],
  rhythm:["A new bit changes the next delay","Three live cells choose when to visit the next block. On the slow path a rewritten marker participates in the next decision.",
    "Choose AB = 01 for the slow path and 11 for fast. Try 4–36 blocks. With 13, 24 or 35 on the slow path, flip the final control bit."],
  junction:["Compare two distances","Two signals race toward a fixed window. Their arrival order compares two numbers. Four more ticks put the equality bit at site 3.",
    "Enter k from 0–3 and n from 0–5. Try 1/2, 1/1 and 2/1. Only two patches interrupt the repeating background. The proof covers all nonnegative lengths."],
  eqcounter:["Equality starts a counter","A fixed detector compares two distances. Its equality bit becomes the starting count for a program of your choice.",
    "Try 1/1/00101 and 1/2/00101. Use k from 0–3, n from k to 5, then one to six binary commands. Flip site 3 after the comparison to change the first count."],
  port:["Pass an XOR to a new counter","An old count meets a switch. Their comparison determines the starting count for a fresh program on the same Rule 30 run.",
    "Choose switch 1 and compare 3/00101 with 4/00101. Try counts 3–30 and up to six commands. This setup uses a different receiver from Read after reset."],

  compass:["Read a count after reset","A register grows, resets and starts again. The old value can still affect a later calculation while new instructions run.",
    "Try 12/1101 and 13/1101. After the same three instructions both counts are 2. Compare the three cells at tick 2,690 and the next row."],
  borrow:["Subtract one in Rule 30","A borrow travels through a binary number. Each new digit helps decide whether the next digit must change.",
    "Enter up to sixteen bits. With incoming borrow 1, 101000 becomes 100111. Flip the third write to interrupt the borrow."],
  addressed:["Write before choosing","A moving address writes an option into a cleared slot. It selects one of two bits and carries that answer into the next record.",
    "Choose the initial address A. Try 111 from zero and flip the selected cell after tick 1,918."],
  far:["Carry a gate into NAND","Two physical lengths are compared. On equality a gate result enters a NAND accumulator that can keep computing.",
    "Enter data count D, left count R and gate 0–F. Try 8/8/6, 8/9/6 or 9/8/6. Add /1?0-1? for more commands."],
  quarter:["A two-bit register with carry","Two input cells load a moving binary register. Every 30 ticks it adds one. A selected gate then combines both digits and writes an accumulator.",
    "Try 8/8/C with AB = 11. C selects the high bit. Flip a cell at tick 180 and follow its effect through the next five crossings."],
  distance:["How far until zero?","Every 30 ticks a twelve-cell block disappears. The detector reads 01 exactly when the last block has gone.",
    "Enter 1–32 blocks and an odd hexadecimal payload. For 12/9B, the first 01 occurs at tick 360."],
  marked:["Two gates on a running clock","A first report supplies a gate result to a second gate. The same detectors watch every tick and the clock keeps running.",
    "Try 6/2/A with AB = 11. This requests XOR, followed by gate 2 on A and the XOR result. Flip the latch and compare the second report."],
  outpost:["A NAND outside the register","Two distant inputs form an OR. A third input joins it in a NAND well outside the original register. The answer returns to the clock.",
    "Choose V, U and W. Enter 7, 163 or 274 to change the OR, the traveling V or the NAND result in a diagnostic copy."],
  remotegate:["Compute away from the receiver","Two possible commands send a bit away and receive a computed answer. The first marked instruction reads V OR U or NOT V.",
    "Choose OR or NOT. Flip the bit at site 55 on tick 168. When U is one, OR ignores the change."],
  returnline:["Leave the original register","A bit starts at site 2. It reaches sites 55 and 47 outside the initial 32 cells before returning to the original receiver.",
    "Choose V and enter 168 or 248 as the comparison time. Flip that cell and inspect the first marked instruction."],
  counted:["Two routes, one register","Two different countdowns deliver a bit to the same site at the same tick. A shared program uses the result to decide whether a fixed detector will ever light up.",
    "Choose Long or Short and two input bits. Try 2/6/2 for distance 2, XOR and accepting state 2. Compare the register at tick 684."],
  remote:["Two records come back","Site 1 sends two bits to distant sites 510 and 238. After ten quiet reads the same station computes XNOR of the two records.",
    "Choose PQ to vary the two inputs. With 00, flip record 510 or 238 at tick 544. Compare the reader at 3,299."],
  quad:["Read beyond the seed","A stationary controller reads the same site every 272 ticks. One result affects a new input beyond the last initial bit. That input helps determine a later AND.",
    "Enter 35 to alter the first read, or 1088 to change only site 26 before the AND. Compare the answer at 1,123."],
  radial:["A moving NOR selects a record","A NOR produces an address. A second NOR clears the register. The third receives the selected bit while both original records survive.",
    "Choose PQAB. For 1110, flip the computed address at tick 1 to read A instead of B. The comparison is available for PQ = 11, or 00 with different A and B."],
  pace:["NAND sets the next instruction time","A register controls how soon the next NAND starts. Storing one gives an eight-tick interval. Storing zero takes sixteen. The same test drives the clock indefinitely.",
    "With AB = 01 and 6/E, the first marked pair appears at 21. Flip the latch at 24. The next instruction moves from 37 to 29."],
  timed:["Read exactly once","An independent timer requests one round of the running computation. One of two patterns appears at the chosen time. Neither can ever appear again.",
    "Try rounds 38 and 39 on the same ABC for AND and NAND. Try 52 to use all three inputs."],
  transit:["Watch all 512 nine-bit words","Nine readers move one site right at each tick. A single finite input shows every possible nine-bit word by tick 1,685.",
    "Type the nine physical bits to find, left to right. Only the observation time changes. The starting row stays fixed."],
  switch:["A second write steers later addresses","One bit picks a destination. The updated pair selects an input and the low cell is written again. Its answer can redirect every later address.",
    "Use 3000/3110/3001/3111 and flip the second write at tick 12. Compare which member of each later pair is changed."],
  contact:["Two writes to one moving target","A cell stores D XOR H. After 642 links the value returns on the same path. X and H then control a second write.",
    "Supply XHD. For 011, compare the first write at tick 25 with the recovered bit at 17,968. Flip the first write to test the connection."],
  ripple:["Three independent bits on a loop","A fixed set of three moving cells returns every 256 ticks. Two carry operations make all eight states appear. The surrounding 19 cells reset on every return.",
    "Pick the initial ABC and choose up to 16 returns. Compare the initial state with the eighth visit."],
  dyadic:["One gate hands its target to the next","Three controlled flips share a moving target. Each result is the next gate’s first operand. Every stage takes four times as long as the previous one.",
    "Try different launch numbers from 0 through 127. They use the same initial row. The reader starts 256 ticks later for each step in launch number."],
  unary:["An autonomous counter","Each seven-cell block counts once. The growing word to its right decides when to add, subtract or hold. An attempted subtraction at zero triggers a fixed detector.",
    "Try 3. The counter rises three times and falls six times before it reports. Try 4 with the same payload to see why no report can ever occur."],
  policy:["One gate counts, another carries a bit","Two input sites drive two independent gates. The first selects an increase or decrease. The second result returns every eight ticks at a site chosen by the new count.",
    "Enter G/H/start. With 6/8/3, XOR requests subtraction and AND supplies the second answer. Change the two input bits or start at 0."],
  handoff:["Feed the count into NAND","A count of one becomes either zero or two. The other gate can stop the run early. On a miss, the new count becomes the input to a NAND.",
    "With 6/8 and AB = 10 the count reaches 0. The NAND writes 1 at tick 305 and reports next tick. Try 00 or 11 for two different endings."],
  counterflip:["Change the alarm, keep the count","Two results travel together. The comparison flips one cell on the return path. The count stays fixed and the detector changes between reporting and permanent silence.",
    "Both gates use the same opcode. Try 6 on AB = 00 and flip the control at 138. Compare the selected bit at 157 and the detector at 205."],
  dualread:["Use both outputs after a clear","Two NANDs and a clear leave enough data to recover Q = A XOR B and R = NOT A. A second decoder computes any gate on Q and R while preserving R.",
    "Choose 8 for AND. Inspect the two stored answers at tick 5,700 and the new result at 6,000."],
  third:["Combine a stored result with C","The first two inputs generate an XOR. A new pulse brings C. The next decoder computes any binary gate on the recovered XOR and C.",
    "Use 6 and try all eight input triples for three-bit parity. The 100-tick NAND in the middle is a real write."],
  drive:["Do both stored bits matter?","One test reads Q AND NOT R. Changing either Q or R at the handoff can change a report into permanent silence.",
    "Keep AB = 10. Enter Q or R and flip the chosen cell just after tick 5,600. Compare the final register at tick 6,000."],
  bankroute:["A selector becomes the next operand","A pair of computed bits chooses which site keeps changing. After a delay, one bit is tested and the other can go straight into another NAND.",
    "Use AB = 11. Change the delay from 1 through 12 pairs. Each pair adds eight ticks before the test."],
  bankpoll:["Program a test on a live pair","Two input sites produce an XOR and a selector. Choose one of 16 tests on the two stored results. A positive result reports during the test itself.",
    "Try AND with 8. Compare inputs 01 and 10. Both have the same XOR but choose different locations."],
  bankflip:["Change the selected site","One of two sites alternates every four ticks. Changing just the selected cell keeps the location but reverses its signal at each later read before release.",
    "Change the delay from 1 to 12 pairs. Flip site 8 just after tick 41 and follow the next read at tick 45."],
  compose:["Two gates, one live connection","The first gate sends a bit to site 2. The second uses it alongside A or B. Two fixed patterns report the answers in order, then stay silent forever.",
    "Try 6/2/A with AB = 11. Flip the sum at tick 64. The carry changes from 1 at tick 140 to 0 at tick 92. Pick other gates below."],
  outputs:["Two answers from the same inputs","The same two cells receive two answers in sequence. Choose two gates independently to try any of the 256 ways to map two bits to two bits.",
    "Try 6/8 for sum and carry. The first transfer supplies B. Flip that capture to check that both answers use the bit actually stored."],
  travelpair:["Two registers feed each other","Each NAND writes its answer into X and moves the old X into Y. The next operation sees both. On a repeating background this handoff can continue forever.",
    "Use N for NAND and T to toggle Y. Try NNNNNN or TNNNTT with any two inputs. Each command is already encoded in the initial row."],
  frontnor:["A NAND starts a chain of NOR gates","Two cells supply NAND. Its result meets a fresh bit two sites away. The next site receives their NOR and feeds it to another gate.",
    "Enter up to eight bits. With XY = 11 try 00101. Compare the OR checkpoint with the next NOR output."],
  recall:["What survives a clear?","Run two NANDs and clear the register. Sixteen cells farther right remember the answers to all sixteen two-input gates. One of them decides whether the detector ever fires.",
    "Select a gate below or enter its hex digit. In the AND example, flip site 70 after tick 300 and watch what happens to the first report."],
  reload:["Use the answer after a clear","First erase the register. Then bring a stored gate answer back to the same cell. The next NAND reads that result and writes again on the same run.",
    "A and B feed the chosen gate. C feeds the final NAND. Playback starts just before the first input arrives. Rewind to see the preparation."],
  tasks:["A program with loads and tests","A single starting row contains the instructions, the inputs and the test schedule. The first test that sees one ends the program.",
    "Separate up to 12 steps with /. A load like 610 means gate 6 on inputs 10. Add up to three loads. The other commands are 0, 1, − and ?."],
  storecmd:["Write, clear and test","A one-bit accumulator lives at site 2. Each command arrives from the left. A test can end the run before the last instruction.",
    "Use up to 16 steps. A digit applies NAND with that bit, − clears, and ? tests. Try 111?01 and 11?01 to compare two outcomes."],
  select:["Choose a gate by waiting","The program selects any two-input gate by specifying how long to keep a four-tick loop running. The two input sites stay fixed.",
    "Choose any hex gate and AB. For gate 5, compare 00 with 01. Both report, but at different times. Then change A."],
  quick:["A register every eight ticks","Two cells keep a copy of one bit. Every round writes a new value. At least once every 17 rounds the next value comes directly from site 4.",
    "Try 4CB3F1163 for the longest wait or 95AEBB for eight high sums. Flip the first transferred bit halfway through its journey."],
  gate8:["Feed any gate into NAND","A chosen function of A and B fills both register cells after eight rounds. The ninth round combines that result with C.",
    "Enter a gate from 0 to F and choose ABC. Compare ticks 64 and 72. Keep A and B fixed and change only C."],
  chain8:["Two NANDs in 32 ticks","The same two stationary cells supply the first NAND result to a second NAND. A fixed detector can observe both answers.",
    "Enter A, B and C as three bits. Try 111, 101 and 100 to see an early alarm, a late alarm or neither."],
  beacon:["Which station will keep running?","A Boolean gate selects between two clock positions. One station reports repeatedly. The other stays silent for the entire orbit.",
    "Enter one gate, 0 through F. For XOR, compare 10 with 11. Changing one input moves the active clock seven sites."],
  schedule:["Program eight branch decisions","Choose the decisions in advance. The compiler puts thirteen bits in the initial row, and the controller takes the requested path on each of its first eight visits.",
    "Enter exactly eight bits, earliest first. Choose a result below to jump to its detector reading."],
  adder:["Add two distant bits","After 63 quiet rounds the controller reports the low bit and carry of A + B. The two original inputs can still be read separately afterward.",
    "Try 11 for a carry or 10 for a sum of one. Rewind to find the two input cells. Playback begins just before the first arithmetic result."],
  front:["Write into untouched cells","Two input bits determine what a traveling signal writes into fresh cells on its left. The same answer appears at another new site every 390 ticks.",
    "Choose NAND or Y implies X. Enter XY. Compare the gate result with the unmodified background at sites −522, −618 and farther left."],
  live:["Program all 256 state maps","A two-bit state selects a physical read. That result selects a second read, and the pair drives a programmable transition. Try rewriting the four choices.",
    "Each digit gives the next state for 00, 01, 10 or 11, in that order. Enter up to six tables separated by /. Flip the first selected bit to redirect the second read."],
  twin:["One NAND feeds the next","A gate visits the same target twice. Its output becomes an input to the next gate. When the supplied commands run out, the repeated background keeps inverting the bit.",
    "Use up to six CZ pairs separated by /. Try 11 to copy, 10 to invert, 00 to set, or 01 to clear."],
  target:["Write into a stored target","Each record brings an enable bit and an old target. A gate updates that target and forwards the result to the next gate.",
    "Enter up to eight BD pairs without spaces. Try 111010 and flip the first write. Then use 110010 to see an early reset."],
  supply:["A repeating supply of targets","The starting row contains a cycle of records. Every 330 ticks another old target becomes the next input. The same rule runs without a last record.",
    "Enter up to eight BD pairs without spaces. Try 111010. Every third record inverts the running bit. Flip the first write to reverse the later outputs."],
  mini:["A new write every 28 ticks","A stored target becomes the next operand on a single Rule 30 run. After a finite program, the fixed background supplies more targets forever.",
    "Use up to eight BD pairs without spaces, or − for no initial pairs. Flip the first output after the finite program and compare every later bit."],
};

export const controllerNotes={
  ...haltNotes,
  stopcell:["Why can only a turn complete the pattern?",
    "The word grows by ten bits in each eleven-tick pass. A test of its low bits can send a signal back to the left. On these two inputs the first 23 decisions agree.",
    "The intact background repeats every 137 sites and shifts 25 sites per tick. Eleven shifts move it one site modulo 137. If site 0 goes from 1 to 0, its left neighbor started high. So on intact background the last reading must be 1.",
    "A successful turn sends a marker through the station and forces a final zero in some candidate. This works for every word on this machine. Whether the machine can run arbitrary programs is open.",
    "QUICK_LIBRARY_STEER_SIGNAL",["QuickLibrarySteerHeard","exactSignal",55],["QuickLibrarySteerSignalRead","decision",47],["QuickLibrarySteerSignalRead","silent",64]],
  siren:["What happens after the program writes 0110?",
    "Encode an ordinary zero as 0000 and a one as 1000. The first marked instruction on a one writes 0110. Its adjacent ones set it apart from every earlier tape. Reading this flag produces two more copies.",
    "The demonstration isolates storage at address zero. After the chosen output, inspect the band every 32 ticks. When the first clear band arrives, the tap just to its left is low only for the flag. An earlier low would give the wrong answer.",
    "For a full program the first flag also changes a physical cell. Finding the launch and the end of the queue still takes an external reader with growing memory. A raw 0110 can occur elsewhere.",
    "COMPASS_SIREN",["CompassSirenPhysical","detectsPair",66],["CompassSirenNext","decides",93],["CompassSirenGate","firstGate",113]],
  bell:["Which pulse belongs to the program?",
    "The first of four instructions appends a one when it reads a one. The remaining three append nothing. The second instruction is marked. The program reports if this instruction consumes a one.",
    "At a launch, cells t + 10 and t + 11 are both zero exactly when the tape starts with a one in the marked phase. Cell t + 9 is high. Rule 30 computes NOR at site t + 10 on the next tick. The same triple appears between commands.",
    "This compact example uses a fixed table. The general construction can put an arbitrary program into the row. The gate output repeats every 13 ticks, so an observer must still identify the launches. The simulator updates a moving strip with a 143-cell repeating tail.",
    "COMPASS_BELL",["CompassBellSignal","visible",16],["CompassBellExample","generated",35],["CompassBellExample","early",41],["CompassBellOutput","onPulse",52]],
  qcontact:["The first 01 or silence forever",
    "On input 1 the only instruction consumes one and appends one. On input 0 it consumes zero and the tape empties. This is a modified Queue board with a return path to two fixed sites.",
    "The prepared reader captures a cell at tick 5,824. Try both inputs. The detector fires on 0. On 1 it reaches a region of states proved to stay silent. Flipping just the captured cell reverses the answer in a diagnostic run.",
    "The proof allows arbitrary runs of zeros around one variable bit and any prescribed number of prior re-appends. The read time depends on these parameters. A general program would need a trigger that can respond at an unknown time.",
    "COMPASS_QUEUE_STATION",["CompassQueueStationChoice","exact",111],["CompassQueueStationRead","reread",33],["CompassQueueStationRead","singleCell",52]],
  tagmark:["A marked one at the start of a step",
    "Three instructions repeat. On a one they append 10, 01 and the empty string. A one at the start of instruction 2 is the marked event. The first two bits here are both zero, so these examples require no appends.",
    "At an instruction boundary, sites t + 70 to t + 72 give the phase and head. Site t + 119 alone signals a marked one. On either tape it also lights at tick 32, between instructions. Watched continuously, this line lights within 384 ticks for every input.",
    "The observer finds each boundary by looking for a clear band farther left. This changes no cells. If you remove the observer, the identical run continues but the mark alone cannot distinguish the two inputs.",
    "COMPASS_RING",["CompassRingTriple","triple",21],["CompassRingRun","pilot",76],["CompassRingBoundary","raw",15],["CompassRingTrial","pilotTrial",72]],
  walk:["A fixed walk visits every pair",
    "Each bank stores a word. Count its ones to get the amount. The controller sets or clears one bit in one bank while preserving the other bits. The two low records are at sites t − 5 and t − 6.",
    "Block h starts at rank 32h + 3. A scan writes zero at site −2, then reads that record again at tick 98. Changing the write switches the destination of a later operation even though the low pair is 00 in both runs at tick 120.",
    "Every pair occurs arbitrarily late, in an order fixed by a single increasing rank. General control over which bank changes next remains open.",
    "WATCH_HEAD_WALK",["WatchHeadWalkGate","Machine.literal",86],["WatchHeadWalkPair","fork",41],["WatchHeadWalkGuard","Machine.recurs",96],["WatchHeadWalkDecode","Machine.visits",73]],
  slots:["An address determines the return time",
    "Write the reservation number in binary and append a one for slot zero. The first zero counting from the right gives the free address j. A scan occupies it and adds j to U. Then V catches up in j visits.",
    "A complete cycle takes 46 times two to the power j ticks. Each allocation pushes the scan farther out. Higher reservations survive. Changing just the first write in the diagnostic copy reverses the next probe there.",
    "This version can only occupy slots. The free and reuse example gives the same physical pulses a different interpretation.",
    "WATCH_HEAD_SLOTS",["WatchHeadSlotsCycle","Engine.unbounded",59],["WatchHeadSlotsReturn","Engine.reuse",72],["WatchHeadSlotsEdit","Engine.redirect",63],["WatchHeadSlotsFork","fork",105]],
  reclaim:["One record is free again",
    "As in the first free slot example, append a one to the binary reservation number to get the initial bitmap. Every 92 ticks the scan occupies the lowest free slot and clears all lower positive slots.",
    "In the default run, site 76 holds one at tick 50. Site 167 reads one at tick 141. These cells lie on the same moving line. A zero at site 168 on the next tick finishes the reuse.",
    "The diagnostic copy replaces one release with zero. The scan continues past the freed slot. In the ordinary run the whole bitmap increases by two per cycle. The release order is fixed.",
    "WATCH_HEAD_REFUND",["WatchHeadRefundReuse","Machine.immediate",67],["WatchHeadRefundGrowth","Machine.churn",50],["WatchHeadRefundEdit","Machine.redirect",17]],
  tagqueue:["How does the reader know when to restart?",
    "The table alternates between two entries. A four-cell header displays their codes. The observer reads the next letter with one or two probes. To append a letter, it searches for the end of the tape and then waits for a saved band of cells to return.",
    "The external reader carries information from one observation to the next. In a general run it can need an arbitrarily wide band. An empty test inside a search is different from an empty test at a command boundary.",
    "Lean proves the correspondence for arbitrary cyclic tag tables and tapes. The two-entry examples show complete commands within 524,288 ticks. An exact local alarm and a physical way of selecting command boundaries remain open.",
    "COMPASS_QUEUE",["CompassQueueState","command",28],["CompassQueueTrial","exactTrial",74],["CompassQueueMarked","marked",70],["CompassQueueBoundary","noMovingTest",35]],
  tide:["How far can an input reach?",
    "With index n the encounter is at tick T = 42n + 24. The remote bit b starts at site T + 1. Call the first tail bit c. The two bits reach a word whose left edge is the first difference from repeating material.",
    "At tick T + 1 sites 0 and 1 show NOT b and b OR c. The pairs 01, 10 and 11 mean a loss of zero, one and two cells. Site 0 first lights at T + 1 + b. The edge followed the same path for either b up to tick T.",
    "All preparation happens before time zero. High NOR outputs keep shortening the word, yet its width eventually exceeds every bound. Only one remote encounter has been programmed.",
    "TIDE",["TideReader","samePath",131],["TideChoice","choice",60],["TideReport","report",65],["TideNor","recurring",80],["TideGrowth","diverges",131]],
  sweepread:["One comparison sends the scan farther",
    "Number the bits X₀, Y₀, X₁, Y₁ and so on, starting at address zero. The first command ends at address 4. It writes a one for 1/2 and a zero for 5/6. The next two commands change addresses 1 and 0.",
    "The fourth command compares addresses 3 and 4. Two ones end the search at 3. A one and a zero extend it to 6. The earlier answer determines whether Y or X changes. Other digits keep their values.",
    "The observer reads a moving strip. Cells farther left cannot affect it. The word pairs follow the measured addresses. Over the long run the ranks on this board eventually merge, possibly after different numbers of commands.",
    "COMPASS_SWEEP",["CompassSweepEncoding","loop",38],["CompassSweepRestore","restore",25],["CompassSweepWitness","feedback",44],["CompassTritMerge","coalesce",59]],
  tritloop:["Two ways through the same scan",
    "These inputs use a ternary interpretation of the scan. Division by three moves the low digit of X into the position that controls Y. The pairs 0/2 and 2/2 become 0/2 and 0/0.",
    "In both runs the second command visits addresses 1 and 2. At tick 12,512 site 12,485 is one for a decrement and zero for a reload. The new pairs at the next return are 0/1 and 1/2. This distinction works for arbitrarily large quotients.",
    "Arbitrarily long stretches of the counter loop occur. For one fixed board, every pair of initial ranks has a common future. A fixed computable test of the moving row has decidable eventual acceptance under that restriction. Absolute site tests are outside this result.",
    "COMPASS_TRIT",["CompassTritFixed","decideNext",41],["CompassTritEdit","denied",52],["CompassTritProgram","cycles",38],["CompassTritMoving","Panel.moving",57]],
  threegate:["Three inputs, one growing record",
    "The first input R is at site 1. The other two are six and eight cells to its right. Each gate moves the answer two sites left. It also grows the memory by 16 cells in the moving frame. A decoder can recover earlier data from that memory.",
    "The two inputs 101/256 differ only at site 257 when the remote bit changes. The first different answer appears at tick 1,330. In the diagnostic copy, T changes just after the last gate reads its inputs. For other starting triples the diagnostic changes the initial T instead.",
    "Lean proves the gate rule at every visit and the comparison at distance 256. The other distances are finite replays. A way to request and rewrite an arbitrary earlier record is still missing.",
    "PORT_WRITE",["PortWriteGateRun","Ready.physical",68],["PortWriteGateChoice","Ready.sensitive",104],["PortWriteGateWitness","answer",56],["PortWriteGateRead","snapshot",62]],
  equity:["An equality test that keeps running",
    "A larger U gives a 46-tick visit. On a tie, command 01 increases U by one and 00 increases it by two. Either takes 3,818 ticks. One or two short visits then restore equality. The continuation alternates the two commands.",
    "For 1/0 and 01 the first tie is at tick 46. At tick 1,081 a new operand is zero. Flipping it changes the gate at 1,148. The two runs reach 2/2 and 3/2 at tick 3,910. The same cell two ticks later distinguishes them. For 00 the diagnostic clears the later gain control instead.",
    "Both amounts grow without bound. They share a clock, and after the first tie their difference is at most two. This limits their use as independent counters.",
    "WATCH_HEAD_EQUITY",["WatchHeadEquityRun","Engine.step",46],["WatchHeadEquityRead","Engine.parsed",113],["WatchHeadEquityRepeat","Engine.unbounded",66],["WatchHeadEquityRepeat","Engine.last",79]],
  renew:["Two numbers on one growing row",
    "At each visit the extreme ones give the lengths. Three cells near the right endpoint give the parities and the address. This is enough to recover both amounts directly from one row, even after many operations.",
    "For the comparison, choose U = 128u+1 and V = 128d+2 with d at most u. The lab offers u and d from 0 to 3. After the first increment, NOR of the two parities must arrive at the same time as a second pulse. Both the lengths and the bits matter.",
    "The controller alternates between U and V. A diagnostic edit at tick 7 exchanges the two update orders. On ordinary runs the comparison recurs at larger amounts with the same difference. It writes to a separate pair. We still need that answer to select the next increment.",
    "WATCH_HEAD_RENEW",["WatchHeadRenewCounts","Holds.keep",78],["WatchHeadRenewChoice","Input.switch",68],["WatchHeadRenewGrowth","Input.synchronized",87],["WatchHeadRenewReturn","Input.full",88]],
  deck:["Two probes of the same memory",
    "A fixed station first chooses one of two input bits. At tick 208 all thirteen register sites are in the zero pattern. At tick 220 site 12 reads the bit the station skipped earlier.",
    "Call the first selection S and the skipped value U. The next probe sees S OR U. A high U suppresses the result, leaving (NOT U) AND S at tick 416. Each later test bit can clear the address. The final pair is supplied in advance.",
    "The 117-cell detector can match at tick 312 when U is one and at tick 104(n+5) when the final selection is one. Here n counts the intervening tests. The proof covers every tick for any finite number of tests. The two recovered values come from growing memory. The distant pair comes from the initial tape.",
    "QUICK_LIBRARY_PULSE_DECK",["QuickLibraryPulseDeckRead","PairRead.both",105],["QuickLibraryPulseDeckReach","Reach.addressed",69],["QuickLibraryPulseDeckReach","Reach.reports",105]],
  listen:["A receiver shared by every word",
    "The green cells at the start are the word, read from right to left. During the run watch Z, just to the left of the slowest digit. The decoder only sees whether Z changes between successive ticks.",
    "The decoder compares these changes with every phase of a known reference orbit. It reveals a digit as soon as all remaining words agree. The lookup runs in the lab. The cellular automaton itself performs a different operation. It uses each new write at the next visit of the neighboring clock.",
    "For m bits put p = 2 raised to m−1. The next two cells Y and A give the change E = Y OR A. After p ticks Y complements and A repeats, so A is the AND of the two changes. When A is zero, E reveals Y. When A is one, Y complements at the next tick. The full 2p changes distinguish all words.",
    "RAY_LISTEN",["RayListenPhase","readsWord",68],["RayListenPhase","readsAt",96],["RayListenPower","complete",32],["RayListenRotate","Visit.transfer",19],["RayListenCross","exact_table",97]],
  balances:["Two tests on the same run",
    "Start with A and B. The circuit adds one to B and leaves A alone. A tie after that increment lowers V by one. Otherwise the write changes U by one. A new equality test uses the changed U and V together.",
    "Compare 3/2/6/5 with 3/4/6/5. The first run takes 6 and 5 to 6 and 4, then writes 00. The second takes them to 5 and 5, then writes 11. Changing one low bit after the first write can redirect the second test.",
    "A is odd and B starts at least A−1. The low bits X and Y encode U = 4u+1+X and V = 4d+1−Y with d ≤ u. After the write equality requires both u = d and NOR of the two new bits. The comparisons recur while A and B grow. U and V start each repetition at their original values.",
    "WATCH_HEAD_CASCADE",["WatchHeadCascadeRun","Input.compute",57],["WatchHeadCascadeRun","Input.stored",71],["WatchHeadCascadeRun","Input.through",89],["WatchHeadCascadeRepeat","Input.full",64]],
  gray:["One changed bit, every other bit retained",
    "Read the bits of X and Y alternately, starting at the low end. X0 is followed by Y0, then X1, then Y1. A moving scan passes zeros and stops on its first high flag. Only the selected record changes.",
    "On the next visit the new logical bit itself supplies the stop flag for the next record in the opposite word. In the diagnostic copy, changing one cell just after the first write reverses the stop decision. We do not assign logical words to the edited row.",
    "The interleaved words form the reflected binary Gray code of a rank n. The address is the first zero in n. Each command adds one to n. Both words grow without bound, but the rank fixes every subsequent update. This display uses an empty payload and a clock factor of 32.",
    "COMPASS_GRAY",["CompassGrayFeedback","Panel.use",107],["CompassGrayBranch","Panel.opposite",53],["CompassGrayBranch","Panel.unbounded",82],["CompassGrayEncoding","Gray.loop",143]],
  writeback:["A decision survives a reset",
    "Enter two bits A and B. Both copies of NAND appear at tick 11. At tick 22 the controller has moved right by two sites. Its new memory starts with A AND NOT B. For input 10 this is one. For all other inputs it is zero.",
    "A zero restores the controller again at tick 44. Changing just site 113 reverses this decision for every input. For 10, changing just site 109 at the earlier gate also reverses the decision. The diagnostic takes effect after the selected reading.",
    "For input 10 without edits the fixed sites −137 and 0 first differ at tick 351. The other three ordinary runs keep those sites equal forever. Each successful reset adds 20 memory cells. The previous contents are recoverable, but a program for reading arbitrary old records remains open.",
    "MOTOR_LOOP",["MotorLoopCausal","Loop.autonomous",103],["MotorLoopCausal","Loop.second_attempt",89],["MotorLoopFirst","Loop.first_report",50],["MotorLoopAlarm","Loop.alarm",53],["MotorLoop","Loop.orbit",90]],
  twowrites:["The read follows the write",
    "The four cells are shown in A Y Z W order, from right to left. The entire register travels one site right per tick. Read it every 32 ticks.",
    "With A = 1 the machine toggles Y and adds Z to W by XOR. With A = 0 it toggles Z and adds Y to W. A always flips. At tick 64 the default run has used the new Y from tick 32.",
    "All four bits return after four sweeps. The operation can repeat indefinitely. The choice of destination follows a fixed alternating pattern.",
    "WATCH_HEAD_CHOICE",["WatchHeadChoice","Ready.consume",165],["WatchHeadChoiceRead","Ready.dependency",50],["WatchHeadChoiceTape","scan",131]],
  routed:["Two sweeps restore both records",
    "Sites 1 and 2 hold A and B. At tick 15 their NAND appears at site −10. A zero selects Y, a one selects Z. Only the selected record changes during the first sweep.",
    "At tick 2,063 the physical read is the complement of the changed Z or the complement of the changed Y XOR the intact Z. At tick 4,096 both records are restored.",
    "The updated record enters W by XOR for command 11, or U for the other three commands. The command returns intact on every round. The accumulator cannot send a new decision back to those faster moving command cells.",
    "WATCH_HEAD_ROUTE",["WatchHeadRouteRound","Config.repeat",84],["WatchHeadRouteWrite","Config.exchange",164],["WatchHeadRouteUse","Config.depend",99]],
  glider:["One pulse, many writes",
    "Every 390 ticks the signal reaches another record, 133 sites to the left. Its enable is the AND of the two trigger cells. The same signal reappears at each boundary.",
    "An enabled pulse complements the data bit. One tick later another cell copies the new bit. Three ticks after the copy, the report shows the old bit. With the pulse disabled the report is zero.",
    "The proof tracks all the unread records at once. Any finite input works, followed by zeros forever. The enable is regenerated unchanged, so a report cannot yet steer the next pulse.",
    "QUAD_GLIDER",["Quad/GliderRun","Glider.physical",76],["Quad/GliderRun","Glider.orbit",20],["Quad/GliderRun","Glider.signal",59]],
  seam:["The write crosses a record boundary",
    "With trigger 11 the pulse is enabled. Command 0 then complements the next target and command 1 preserves it. Every other trigger leaves both targets unchanged.",
    "A triple p d u supplies command p and target d followed by command u and the opposite target. If d is 1 the second operation starts 375 ticks after the first. With d = 0 it starts after 390 ticks.",
    "The next triple always starts 765 ticks after the preceding one. The proof keeps every unread record ready. Later commands still come from the initial tape.",
    "QUAD_TRANSFER",["Quad/GliderProgram","Transfer.physical",82],["Quad/GliderProgram","Transfer.selected",110],["Quad/GliderProgram","Transfer.detect",131]],
  duplex:["A single zero word for both signs",
    "The moving register stores a signed integer. Its direction bit is preserved. The two low digits update as a binary increment or decrement on each 310-tick round.",
    "The detector stays between sites −7 and 3. The eleven cells read 11010101000 precisely at a zero crossing. The register keeps going after that tick.",
    "The displayed range limits the initial row size in this simulator. The proof covers all integers and either direction. A program that branches on the zero signal would need another connection.",
    "COMPASS_DUPLEX",["CompassDuplexCounter","Duplex.signal",122],["CompassDuplexEncoding","Duplex.simulates",82],["CompassDuplexEncoding","Duplex.halts",86]],
  carryscan:["The same path carries successive writes",
    "A scan starts every tick at the right edge. It travels left across zeros to the first one. Each bit it crosses is rewritten. Shorter scans can be underway while a long scan is still running.",
    "Digit 3 is six sites behind the source. At tick 8 it holds a raw 1. The crossing writes 0 at tick 11. The bit changes at tick 12 and returns to 0 for the launch at tick 16.",
    "Every digit is visited again. Each scan increments the logical count, preserving the digits above the carry. Changing the digit in this view only moves the observer. There is no instruction here to choose a different operation.",
    "WATCH_HEAD_CONTACT",["WatchHeadCarry","Train.reuse",87],["WatchHeadCarry","Train.ripple",133],["WatchHeadReturn","Armed.transfer",114]],
  walltest:["A fixed test on a growing register",
    "The 4111 program starts with X = 1. After eight passes X returns to 1 and Y increases by two. The detector stays at sites 0 to 6 and checks every tick, including the initial row.",
    "With Y = 0, the only possible words are 0010010, 0111110, 0100000, 0110001, 0101011, 1101010, 0001010 and 1011010. Any other word is a report.",
    "Every positive starting value eventually reports. The first delay can be arbitrarily long. The zero run stays silent even as its counter grows. This test concerns the initial value only.",
    "COMPASS_FOUR_ALARM",["CompassFourAlarm","Wall.nonzero",76],["CompassFourAlarm","Wall.unbounded",94],["CompassFourEncoding","Wall.test",57]],
  fourkey:["What makes the program reversible?",
    "Read D, B, A and C at offsets 5, 4, 1 and 0. A program can toggle D unconditionally. It can toggle B based on D, A based on D and B, and C based on all three earlier inputs.",
    "That gives 1 + 2 + 4 + 8 independent decisions. Every one of the 32,768 keys has a distinct action. The dependency order lets you undo the toggles one at a time.",
    "A pass restores both spacers and the program. After 16 passes the data also return. The growing region behind these cells can still change. Key 4111 uses it to store a higher count.",
    "COMPASS_FOUR",["CompassFour","Four.physical",156],["CompassFourComplete","Four.complete",55],["CompassFourPeriod","Four.period",46]],
  mxloop:["NOR followed by inversion gives OR",
    "The first sample comes from B and the second from C. At tick 246 the ordinary register holds A OR B OR C. Every later sample comes from the evolving row.",
    "The diagnostic flip changes the first NOR at site 7 after tick 54. The second sample still has value C. Compare the two copies of the register at the end of the second pair of commands.",
    "Site 7 at tick 30 + 108k holds the old value. Site 10 at tick 49 + 108k supplies the sample. Their OR becomes the next value. A five-cell detector reports 00001 at tick 101 + 108k exactly when that new value is one.",
    "QUICK_MIXER",["QuickMixerWatch","Execution.absorb",33],["QuickMixerWatch","Execution.first",83],["QuickMixerPair","Mixer.test",82]],
  mxalarm:["One change before the clock starts",
    "Choose slot 29 for the reference row. It first reports at tick 3,233. Any earlier slot changes exactly one initial cell. The controller and the first sixteen positive sites stay identical.",
    "The readout shows both five-cell patterns. Every 11000 means the alarm is still waiting. From the first 00001 onward it repeats every 108 ticks. No other tick can produce the alarm.",
    "In slot j the first detection is at tick 101 + 108j. The proof covers the whole infinite detector trace for thirty specific inputs. Constructing an input for every possible delay is a separate problem.",
    "QUICK_ARRIVAL",["QuickMixerDelay","Delay.unchanged",35],["QuickMixerDelay","Delay.trigger",79],["QuickMixerDelay","Delay.single",43]],
  ribbon:["Keep two bits for the next operation",
    "With CAB alone, the gate updates C to C XOR (A AND B) and retains A and B. It takes 202 ticks. With two extra memory bits, a signal from site 750 instead travels for 808 ticks.",
    "The saved pair and the new target form a neighborhood. With saved bits 10 the next output is the complement of the new target. Select Flip one cell to compare two values of the remote input.",
    "At duration 808 × 16ʳ the gate preserves 4r + 2 preceding bits and the control A. This version accepts arbitrary data beyond B. The construction can chain any finite list of gates. Their locations are fixed at launch.",
    "COMPASS_RIBBON",["CompassToffoli","Mounted.toffoli",53],["CompassCable","Wired.fire",110],["CompassBand","Outcome.second",32],["CompassTrain","Train.compile.execute",163]],
  mxprogram:["Two ways to report a bit",
    "At the start of an instruction sites 7 and 9 hold the same value. S samples site 10 after 19 ticks. E produces 00001 for zero or 11000 for one, then inverts the register. C clears both copies.",
    "Try E/100 and E/000. The one pulse comes three ticks later. Sample and clear never produce either pulse. After a final automatic clear, both patterns stay absent forever.",
    "Every finite list uses the same periodic backgrounds. This player shows up to twelve commands. A separate compiler can repeat a chosen cycle forever with a background that depends on the program.",
    "QUICK_MIXER",["QuickMixerCode","Mixer.compile",61],["QuickMixerFinite","Finite.exact",55],["QuickMixerInput","Mixer.compiler",67]],
  shuttle:["Which record will matter?",
    "The first NOR of P and Q goes to site 43. A stored zero lets A through at tick 2,181. A stored one blocks that read and lets B through at 3,036. Both gates run. The first writable gate returns the complement of the selected bit.",
    "At tick 1,393 you can see the record before an optional diagnostic flip. At tick 1,459 the changed bit reaches home. Compare the data and control at the next two gates.",
    "Each 2,270-tick cycle has stages of 811 and 1,459 ticks. The store, reset, reload and NOR recur on every cycle. Only the first choice has a proof identifying both operands with the original A and B.",
    "QUAD_SHUTTLE",["Quad/ShuttleRead","Mux.autonomous",94],["Quad/ShuttleWatch","Mux.selected",161],["Quad/ShuttleOrbit","Shuttle.stationary",78]],
  rayread:["Two histories, one reader",
    "Each visit starts with the same data word. The initial left patch sets how many writes happen before the read. For visits 1 and 3, both registers, the side bit and the rest of the first 156 cells agree.",
    "The head moves one site right per tick. It checks the first cell of a pair and the OR of the pair. The first difference supplies a register bit. One run produces 01 at sites 0 and 1. The other reaches a set of patterns proved silent forever.",
    "For any depth there are visits with that much agreement and a shared reader that distinguishes them. The reader is prepared for those two histories. Choosing and repeating such reads inside the computation remains open.",
    "WATCH_RAY",["WatchRayLong","Ray.arbitrarily_far",49],["WatchRayPair","Ray.compare",85],["WatchRayStore","Ray.written",56]],
  cascade:["A chain of four returns after reset",
    "The inputs p and q begin at sites 7 and 8. The first joint answer is NAND(p,q) at tick 5,992. The four records lie at sites 1,625, 2,169, 2,441 and 2,985. The first two hold the complement of the answer.",
    "Every read reaches site 7. Eight ticks later the answer is at site 1. Keep and invert commands feed the next implication. With input 11 the reads are 0101. Clearing site 1,625 just after tick 7,616 changes them to 1010. The other inputs to all four implications stay zero.",
    "The 290 instructions repeat every 78,880 ticks. Lean verifies the four transfers for all four inputs during the first cycle. Repeating the same transfers on a changed register in every later cycle remains open.",
    "QUAD_COMMAND_RELAY",["Quad/CommandRelayFinish","unedited",29],["Quad/CommandRelayFinish","intervention",37],["Quad/CommandRelayAlarm","different",35],["Quad/CommandRelayRepeat","recurring",79]],
  quadpair:["Two inputs, one shared gate",
    "Only sites 7 and 8 vary between the four initial rows. By tick 1,088 the first bit p appears at site 1,081 and q at 537. The flag has been set to one twice.",
    "The gate at site 1 gives NAND, forward implication, OR, reverse implication and NAND again. The last four use the previous answer as a flag. Their second inputs are the complement of p, then q, then p, then the complement of q.",
    "The comparison changes the stored p once. The first changed joint answer arrives at tick 5,992. The five named functions describe the original inputs during the first 71 commands.",
    "QUAD_COMMAND_PAIR",["Quad/CommandPairCause","causal",53],["Quad/CommandPairAlarm","uneditedRun",68]],
  quadrecall:["Why the reset matters",
    "Site 7 holds d at the start. The first implication copies it to site 1. The set instruction returns one regardless of d. At tick 544 the flag is identical for the two possible inputs.",
    "Site 537 started blank. At tick 544 it holds the opposite of d. Site 7 gives one on the next twelve reads, then gives the opposite of d at tick 3,808.",
    "The gate copies the recovered value into the next flag. In an ordinary run the 40-cell detector reports at 4,080 exactly for input one. A run with zero could still report later.",
    "QUAD_COMMAND_RECALL",["Quad/CommandRecall","retained",98],["Quad/CommandRecallAlarm","sequence",113]],
  quadlag:["Separate tests of forty locations",
    "The rightmost occupied site starts at 11. The program repeatedly applies implication with the previous flag and the data at site 7. Its first report arrives at tick 24,208.",
    "For index i the first changed data read is at tick 272 × (16 + i). The changed program reports 272 ticks later. For i = 39 the edited site is 2,701 and the report arrives at 15,232.",
    "Each test starts from the same ordinary input and changes one site after 15 instructions. Forty individual effects leave open whether those records can be controlled independently in a single run.",
    "QUAD_COMMAND",["Quad/CommandLag","located",134],["Quad/CommandLagTrace","delayed",134]],
  quadops:["Two cells supply the next instruction",
    "Site 6 physically stores the opposite of P. Site 7 holds D. The instruction chosen by the left controller returns its result at site 1 eight ticks later. That answer becomes P after another 264 ticks.",
    "Clear and set return constants. Keep and invert act on P. Erase computes P AND NOT D. AND, NAND and implication use both inputs. Implication returns zero only when P is one and D is zero.",
    "Any nonempty finite instruction list can repeat on one ultimately periodic controller. The program is fixed at launch. The data word keeps changing between visits.",
    "QUAD_COMMAND",["Quad/CommandProgram","computer",122],["Quad/CommandRepeated","indefinitely",77]],
  vault:["A third cell supplies the next operand",
    "A command consists of a wait digit and a bit b. The registers advance by eight times the wait plus two extra increments if b is zero. The high register now supplies b to a gate that reads H.",
    "The AND survives five more increments. The next transfer writes its complement as the new H and restores the 42-cell register word. With 01 the instruction takes 748 ticks and moves 264 sites left.",
    "The program can repeat forever. The default comparison changes site −300 just after tick 972. This reverses all subsequent stored bits in that loop. A single extra bit still gives bounded storage.",
    "WATCH_VAULT",["WatchVaultRun","computed",51],["WatchVaultCycle","recurring",49],["WatchVaultDecisive","decisive",11]],
  speednand:["Why speed stores a result",
    "Each stage takes 36 ticks per block plus 30 ticks. With 51 the next bit is ready after 210 ticks, 80 sites farther left.",
    "Thirty ticks before a boundary at least two blocks remain exactly when both inputs are one. That case gives a zero. All other cases exhaust the countdown and give a one. The next stage reads the resulting bit.",
    "The six displayed stages form a segment of an infinite run. A finite controller supplies the same cycle on every pass. Change one active input and follow its effect until a command forces the same output on both rows.",
    "WATCH_RELAY_CYCLE",["WatchRelayRepeat","registers",45],["WatchRelayRepeat","counts",105],["WatchRelayEffect","decisive",119]],
  sampler:["One gate, two pulse times",
    "The three initial bits live at sites 7, 12 and 31. At tick 30 the first round starts. The first operand arrives at 49, the first answer is stored at 54, the second operand arrives at 103 and the second answer is stored at 108.",
    "From the beginning of a round, the eight cells at sites 1 through 8 show 01010111 at offsets 22 and 52 for a one, or only at offset 37 for a zero. The comparison flips the stored bit after offset 24. Its later pulse follows the new bit.",
    "The proof allows every finite suffix and covers all rounds. The first two sampled operands can be chosen independently. A way to control the whole stream of later operands remains open.",
    "QUICK_SAMPLE",["QuickLifetimeSampleInput","compiler",100],["QuickLifetimeSampleResult","Program.gates",67],["QuickLifetimeSampleResult","Program.pulses",73]],
  cues:["Four cases set the first delay",
    "The first cue arrives at tick 1 for a leading one and tick 4 for a leading zero. At that instant site 8 gives the first operand. Inverting site 10 gives the second.",
    "The gap to the next cue is 27, 12, 15 or 3 ticks for 00, 01, 10 or 11 respectively. Its site 8 is zero only for 11. The entire row runs from a single initialization.",
    "At every subsequent cue the two inputs agree. NAND of a bit with itself negates it. This explains the alternating answers after the first result.",
    "QUICK_LIFETIME_INPUT",["QuickLifetimeInput","starts",73],["QuickLifetimeInput","computes",85],["QuickLifetimeInput","direct",97]],
  journey:["Return to one address",
    "The left side of the initial row contains the commands. They work for either input bit and any data farther right. At distance n the intermediate gate reads at site 109 + 105n.",
    "One trip takes 6,940 + 2,020n ticks. The default program inverts the input at tick 6,940. The second trip reaches site 214 and returns the same value to site 149 at tick 15,900.",
    "The proof allows any finite list of trips and unbounded distances. Choosing a new destination from returned data is a further step.",
    "COMPASS_TRIP",["CompassStation","Station.step",26],["CompassStation","Station.signal",35],["CompassTrip","Active.edit",86]],
  lasting:["One site farther right every ten ticks",
    "At sample k the viewer reads site 202 + k at tick 4 + 10k. The two runs use the same repeating backgrounds. Every ten samples include at least one difference.",
    "The proof tracks a finite set of possible local patterns. The two trajectories are related by one advance of the sampling clock, which lets the proof control whole windows of differences.",
    "The exact sample within each group can vary. Another construction uses this property to choose a late gate. Carrying one initial bit for a long time still leaves the problem of accumulating many independently accessible results.",
    "COMPASS_PHASE",["CompassPhase","sensitive",111],["CompassPhase","polarity",119],["CompassSingle","read_late",50]],
  dfa:["How a finite automaton runs",
    "The default table for 0 is 0203. Each digit is the next state for inputs 0, 1, 2 and 3. For example, from state 1 a zero goes to state 2. The table for 1 is 1133. A one from state 2 completes the pattern.",
    "A final table 0001 accepts only state 3. The input is compiled into one action per letter before the run. The encoder never needs the answer. The same construction handles every deterministic automaton with four states.",
    "At tick 150 the two cells hold the initial state q + 2r. Each action takes 3,040 ticks and moves them 1,056 sites left. This timed version ends with the answer at site 4. Another construction adds a guard for a fixed 01 detector. The machine still has only four states.",
    "DUET_CLOCK",["DuetAutomaton","decides",98],["DuetDirect","timed",72],["DuetDirect","same_left",35]],
  duetgates:["Choose all 256 simultaneous updates",
    "The first opcode supplies the low bit of each new state and the second supplies its high bit. Each may be any of the 16 Boolean functions. The gate pair becomes a table of four digits.",
    "Three short programs suffice to implement every table. S, X and F map states according to 3102, 1023 and 2302. By using exactly eight such programs for every transition, the timing does not depend on the chosen gates.",
    "The two registers are 32 sites apart after loading. At each boundary Lean verifies the entire 42-cell code for both outputs with arbitrary data to the right. Their values are the actual inputs to the next command.",
    "DUET_CLOCK",["DuetPulseCheck","sound_key",18],["DuetCode","all",46],["DuetDirect","step_pair",57]],
  duetloop:["Where the new state goes",
    "In 3A the two functions are NOT r and q. Following the high bit shows both roles. It decides what is written low next time, then the low result comes back high.",
    "The input bits enter at sites 62 and 85. At tick 150 the pair is at 4 and 36. In the default loop each return takes 790 ticks and moves both cells 276 sites left. The comparison changes site 36 after the first sample.",
    "This shorter compiler solves all the controller equations together. A periodic left tail can depend on the program. The finite screen shows a prefix of an infinite proof. A moving pair still has just four possible states.",
    "WATCH_DUET",["WatchDuetLoop","feedback",83],["WatchDuetFlip","recurrent",130]],
  duetwatch:["One changed cell, two different futures",
    "This version starts from a prepared pair. The 3A table sends state 2 to state 0. At tick 790 the low bit is zero. An even number of crossings returns that zero to site 2. The detector enters a set of states that stay silent forever.",
    "In the comparison copy, changing the high site alone makes the returning low bit one. The next tick has the first 01 at sites 0 and 1. The comparison changes no other site directly.",
    "The shorter instruction sequence has a different duration for each gate pair. The chosen time sets the length of a guard on the left. Its presence excludes an early report. The uniform compiler in the pattern example uses a longer sequence.",
    "WATCH_DUET",["WatchDuetFlip","finite",48],["WatchDuetLiteral","accepts_literal",111]],
  gatepair:["How two gates share a result",
    "The compiler selects one of eight data words from the two opcodes. It can keep, complement or fix each input independently. The first sample computes X. Another write carries the encoded C. A second sample gives the answer.",
    "The middle bit goes directly into the changing row. Lean also checks the diagnostic case. Setting just that bit to V leaves the next write alone and makes the second gate evaluate F(V,C). A chain of arbitrary depth remains open.",
    "The five commands take 2,634 ticks each. The visible answers occupy site 296 at ticks 6,221 and 11,489. Two trailing commands, S and I, label the final gate. A fixed pattern of 5,269 sites reports exactly when its result is one.",
    "SCANNER_CHAIN",["CompassCompiler","compiler",154],["CompassChain","Valid.causal",103],["CompassCompiler","detected",164]],
  writegate:["The gate comes from the initial word",
    "Selecting a gate changes at most seven data bits. The three active commands stay the same. They write A, write B and sample. The inputs enter as separate commands, so choosing the gate requires no knowledge of their values.",
    "A fourth command I labels the read. The detector looks for the one result followed by this label. It can watch the whole run without reporting either earlier write.",
    "One counter returns every 2,634 ticks. Site 296 gives A at 953, B at 3,587 and the desired Boolean function at 6,221. The initial right word above the counter header never exceeds 78.",
    "COMPASS_WRITE",["CompassTable","realize",81],["CompassTagged","seen",42],["CompassTagged","only",53]],
  write:["What the four commands change",
    "S keeps the current sample and I inverts it. Commands 0 and 1 force the requested value. Each has its own two-bit code, which meets the incoming data at the same three sites.",
    "The initial tape contains all the commands. After each command the count returns to one. The data on the right continue changing. The theorem covers arbitrary finite programs.",
    "For code bits D and M, the output is D when M is one and sample XOR D otherwise. At tick 952 the three physical inputs are NOT D, M and NOT sample. Rule 30 computes the output on the next tick.",
    "COMPASS_WRITE",["CompassProgram","At.observe",124],["CompassShort","short_active",22],["CompassSilence","reportsShort",75]],
  scanner:["A finite menu on a repeating machine",
    "All 4,096 twelve-bit patterns occur. An accelerated search chose an input for each pattern and Lean verified all 4,096 witnesses, including the detector timing. Only the starting word comes from that list. The display measures every result and counter from the evolving cells.",
    "This shows how to arrange twelve outputs in advance. A general compiler would also have to work for arbitrarily long computations, with later instructions responding to earlier data.",
    "At tick 2,634k + 953 the output is NOT (A AND (B OR C)) using sites 297 through 299 three ticks earlier. One 2,649-cell detector reports exactly the ones. On input 19,449 its first report comes at tick 29,927.",
    "SCANNER_SEARCH",["CompassPrefixes","correct",44],["CompassExamples","first",23],["CompassExamples","no_report",18]],
  scanraw:["A computed bit feeds the next visit",
    "The result sets a count of zero or one. A second gate always restores one. By the time the counter returns, the word to its right has changed. Another three cells enter the gate.",
    "With input 0 the first two outputs are both one. Flipping just the first result after sampling changes the next inputs from 010 to 101. The new result is zero, even though the controller has returned to the same configuration.",
    "Write the entire right side as an integer. Each pass prepends a fixed 2,634-bit word and runs 2,634 updates x XOR ((x >> 1) OR (x >> 2)). The high bit moves 2,634 sites right per pass. Reusing arbitrarily old data under program control is open.",
    "COMPASS_SCANNER",["CompassScanner","Live.gates",84],["CompassChange","influence",42],["CompassWhole","measure",67]],
  fourpass:["Which subtraction reaches the high digits?",
    "A low pair advances through a four-step cycle. If it starts at 3, only the last subtraction borrows from the higher digits. Starting at 0 needs that borrow immediately. The register uses different arrival times to encode this choice.",
    "The ordinary run subtracts four times at any finite width. The optional change at tick 108 can make all high outputs of the third subtraction change. A fifth subtraction may require a second borrow into the high digits.",
    "The low cells occupy rays 24 and −125. Higher digit k + 2 travels on ray −829 − 500k. Read the five values at ticks 552, 558, 570, 582 and 594 plus 324k. The compact example collects reads. A separate, widely spaced construction gives simultaneous rows.",
    "FOUR",["FourStream","stream",35],["FourRows","rows",59],["FourLogic","feedback",56],["FourFan","broadcast",78]],
  twopass:["One borrow, two dates",
    "An even input borrows from the higher digits in its first subtraction. An odd input waits until the second. Changing just the low write at tick 1 exchanges these two paths.",
    "For the unedited run each result is its predecessor minus one, modulo the word size. The higher register only sees one borrow. The four-pass example uses another low digit to get four dates.",
    "The lowest digit travels on ray 24. Digit k + 1 travels on −281 − 404k. The two result times for each high digit are 204 and 216 plus 264k. At the lowest digit use k = 0.",
    "TWICE",["TwiceRows","rows",45],["TwiceBatch","exact_batch",31],["TwiceChange","borrow_at",18]],
  stagger:["Use a decision twice",
    "With a marker of one the count falls by one within three ticks. With zero it stays put for those three ticks. Every complete 30-tick crossing still removes one block.",
    "The same marker decides whether the receiver loads the high digit or the low digit. Changing the marker to zero with at least six blocks left supplies the low digit. The two digits can agree, in which case the load looks unchanged.",
    "After eight setup blocks, the value at crossing j is 3 − B − 2C + j modulo four. The low digit lies 22 sites beyond the marker. The receiver takes offset 35. A starting marker of one puts the high digit there.",
    "WATCH_STAGGER",["WatchStaggerSwitch","Word.choice",116],["WatchStaggerSwitch","decisive",129],["WatchStaggerCode","aligned",46]],
  rate:["Read a count at a fixed time",
    "A one at the AND gate makes the 15-cell blocks disappear faster. A zero leaves a positive count when the receiver opens. The same receiver works for both inputs.",
    "Site 2 holds the original AND thirty ticks after the check. A 1 command then takes NAND with one, so the accumulator flips. A question mark reports if the new value is one. Otherwise the example enters a set of rows that stay silent forever.",
    "For d ≥ 7, read the AND at site 15d − 7 at tick 27. At tick 36d the fast count is zero. The slow count is at least floor((3d − 2) / 7). The same rule holds if a diagnostic copy changes the computed bit.",
    "WATCH_FIFTEEN",["WatchFifteenProgram","Data.receive",30],["WatchFifteenProgram","Data.use",59],["WatchFifteenProgram","Data.decisive",85]],
  rhythm:["The marker decides the next wait",
    "A fixed fifteen-cell background drives the clock. After the first four blocks, one path always takes 36 ticks per block. The other takes 45, 63 or 81 ticks depending on three cells in the moving data.",
    "In the default example the next marker changes at tick 819. Flipping site 29 after tick 738 makes the detector report at 808 instead. The slow path has an eleven-phase cycle. The finite starting count still limits the number of steps.",
    "With k blocks left, Q, A and B are at sites 15k + 1, 15k + 14 and 15k + 19. The next marker is Q′ = Q XOR (A AND NOT B). The delay is 63 + 18(Q′ − Q). The next decision reads that new marker.",
    "WATCH_FIFTEEN",["WatchFifteenControl","Word.rewrite",89],["WatchFifteenRun","Word.travel",64],["WatchFifteenBit","repeated",122]],
  junction:["Beyond finite-state recognition",
    "The left signal moves one site per tick. The right marker moves six sites left every 41 ticks. Their starting distances use blocks of 4,141 and 606 cells. The same nine sites report which signal comes first. The reader can simply wait.",
    "This tests equal lengths. A finite scanner with m states must reach the same state for two different left lengths i and j between 0 and m. Give both the same right length j. Only one answer is yes. The proof covers the actual input cells, even with a separator. One nonregular comparison still leaves general programmability open.",
    "The detector watches sites −1 through 7. Its first hit comes at 4,141 × min(k,n). With the leftmost bit low, 426 means k < n, 122 means equality and 123 means k > n. The four-tick local rule writes one at site 3 only on 122.",
    "JUNCTION",["JunctionMeet","first",62],["JunctionOutcome","junction",89],["JunctionLanguage","noDFA",78]],
  eqcounter:["A comparison that changes the next write",
    "Cells strictly to the left of the first input prepare a receiver. The three-way report and equality bit are unchanged. When k ≤ n, the receiver loads the result at tick 4,141k + 842. The first count is one for equality and zero otherwise.",
    "A zero command advances a positive count and preserves zero. A one resets a positive count and starts zero at one. The same program works for every permitted right input. We still need the count itself to choose further operations on unbounded memory.",
    "The two rays beginning at −4,141k − 1 and its right neighbor have common histories until the equality bit appears. At tick 4,141k + 842 + 820i the base is −146 − 120i. The marker at offset 3 means zero. At positive c it appears at offset 202c − 2.",
    "JUNCTION",["JunctionControl","chosen",34],["JunctionControl","edited",40],["JunctionControl","readback",59],["JunctionControl","left",99]],
  port:["The old value chooses the new one",
    "The right bit says whether the initial count exceeds the threshold. The left bit is the switch. Rule 30 takes their XOR in a cell that starts the next counter. The same later commands work on either path.",
    "Try flipping just the XOR. The original marker and switch have already done their work. The changed cell is sufficient to redirect the counter. The earlier reset experiment uses those receiver cells for a different program.",
    "For c ≥ 9q + 3 compare c to that threshold at L = 2,020q + 670. Site L holds the XOR at tick L + 1. After 838 more ticks the base is L − 149. Each command then takes 820 ticks and the base moves 120 sites left.",
    "COMPASS_FEEDBACK",["CompassFeedback","resetTest",40],["CompassFeedback","trace",59],["CompassFeedback","controlled",80],["CompassExterior","left",30]],
  marked:["The first two reports",
    "The detectors watch for two patterns, one per answer. The first two hits always return G(A,B), then H(A,R) or H(B,R), where R is the result of G. Later hits are possible.",
    "Flipping site 2 three ticks after the first hit changes the input to H. There is no signal from the simulator to start the next command. The clock continues on its own.",
    "The selected 25-bit program leaves two physical inputs at sites 7 and 14. All 512 choices of gates and retained input work for all four assignments. A latch replacement works with either value. The second hit occurs by tick 437.",
    "QUICK_ECHO",["QuickEchoPair","diagnostic",48],["QuickEchoPair","computer",62],["QuickEchoPair","layout",76]],
  outpost:["A result from beyond site 32",
    "At tick 7, site 166 holds U OR W. At tick 163, site 73 carries V. Their NAND reaches site 51 at tick 274. Only later does the answer reappear near site 1.",
    "From tick 144 through 279 all sites through 32 are identical across all inputs and all three latch replacements. The varying data is physically outside the register during that interval.",
    "The left detector reads sites −6 through 8. The first occurrence of 001010100111000 marks zero, and 001010100011110 marks one. All ordinary runs report at 437, 485 or 613.",
    "QUICK_REMOTE",["QuickFarNandLayout","independent",105],["QuickFarNandLayout","computer",126]],
  remotegate:["Compute on a returning path",
    "The signal V reaches site 55 outside the initial register. Site 35 then holds the command result, which controls the first marked instruction back at the receiver.",
    "The input U occupies site 156. The OR command can use that bit. The NOT command ignores it. The diagnostic changes just the earlier copy of V.",
    "The two distant reads occur at ticks 168 and 275. The fixed detector later gives the computed value. After the report, that value supplies both operands of a NAND.",
    "QUICK_REMOTE",["QuickRemoteLayout","layout",24],["QuickRemoteLayout","independent",89],["QuickRemoteLayout","computer",100]],
  returnline:["A round trip for one bit",
    "The initial right word occupies just 32 sites. Two copies starting with different values of V agree on all sites up to 32 during the two later observations.",
    "A single-cell comparison can change either the first distant copy at site 55 or the next one at site 47. The first marked instruction returns the changed bit.",
    "The first distant site is read at tick 168 and the next at 248. The ordinary first report occurs at 533 or 485. The subsequent NAND gets the returned value twice.",
    "QUICK_REMOTE",["QuickRelay","Loaded.storage",106],["QuickRelay","independent",133],["QuickRelayLayout","second",74]],
  compass:["What survives a reset",
    "A zero command leaves zero in place and increases a positive count by one. A one starts a counter at one or resets a positive counter. The marker moves left for zero and right for a positive count.",
    "A signal from the old marker continues toward the original command. Their later XOR can distinguish counts that reset to the same value. The XOR starts a counter in a separate receiver layout. Preserving this reset and delivering the bit on the same run remains open.",
    "At tick 820i use x = −120i. Count zero has its first difference from the periodic background at x + 3. For positive c it occurs at x + 202c − 2. At delay 2020q + 670 the command and the test c > 9q + 3 meet, provided c ≥ 9q + 3.",
    "COMPASS",["CompassRun","orbit",89],["CompassProbe","gate",19],["CompassProbe","stationary",37]],
  borrow:["A borrow from a written bit",
    "Subtracting one changes each trailing zero to one until the first one becomes zero. The borrow then stops. On all zeros the result wraps to all ones and the final borrow is one.",
    "The new digit controls a second write. Its complement feeds the borrow in the next register. A single changed digit can alter arbitrarily many later writes. The two-pass and four-pass examples show other layouts that read the same digits again.",
    "Let C be the incoming borrow, X the digit and V = X XOR C. A controlled flip writes W = C AND NOT V. Its complement Z controls C′ = C AND Z. The digits satisfy output + initial borrow = input + 2ⁿ × final borrow.",
    "DIAMOND",["DiamondSubtract","arithmetic",32],["DiamondSubtract","subtract",78],["DiamondBatch","batch_live",72]],
  addressed:["Two options in the same row",
    "The low command bit D and address A write B = A OR D. The other option is the complement of G. On zero read B. On one read NOT G. That answer becomes the address at the next step.",
    "Changing the selected site reverses the answer. Changing only the unused option does nothing. All later records still work. This is one moving address bit with the commands supplied in advance.",
    "Round i begins at t = 687 + 2340i and x = −614i. At t + 1231, sites x − 322, x − 321 and x − 312 hold G, B and A. The next address appears at site x − 580.",
    "TRAVELING_DISPATCH",["DispatchRead","resume",51],["DispatchRead","selective",71],["DispatchRead","feedback",85]],
  far:["A length comparison with an output",
    "If D is smaller, the detector sees 01 when the data arrives. If R is smaller, the detector sees 01 one tick after the left program releases. A tie transfers the computed bit instead.",
    "The carried bit inverts every crossing. For even D the accumulator gets the gate result. For odd D it gets the complement. A comparison can change one site along that path.",
    "The first report is at 60 + 30D for D < R and 61 + 30R for R < D. On equality the accumulator loads at 90 + 30R. Each following instruction costs 100 ticks unless an earlier test succeeds.",
    "WATCH_FAR",["WatchFarCode","fixed_program",69],["WatchIntervene","reversal",54]],
  quarter:["Watch the high bit change",
    "Four crossings load the low bit NOT A and the high bit A XNOR B. The value runs through 0, 1, 2 and 3 in order, wrapping back to 0. A carry changes the high bit when the low bit was one.",
    "After matching counts, any of 16 gates can read the pair. A comparison changes just one physical site. Allow five crossings for that change to settle into the opposite high digit.",
    "At tick 120 + 30j the value is (NOT A + 2 × [A = B] + j) mod 4. Offsets 3 and 28 in the payload carry those bits. The selected gate takes 64 ticks and the next NAND uses its result.",
    "WATCH_QUARTER",["WatchQuarter","Word.step",43],["WatchQuarterCode","fixed_program",35],["WatchDivert","decisive",73]],
  distance:["The count is a length",
    "Count complete 000100111110 blocks starting at site 1. The payload beyond them begins with a one, so the boundary can be read without a stored length.",
    "The background on the left repeats twelve cells. It works for any count and every odd positive payload. The payload changes and grows as blocks disappear.",
    "Pack a block by replacing x with 1992 + 4096x. Each crossing takes thirty ticks. The first report at sites 0 and 1 occurs at 30n for n blocks.",
    "WATCH_FAR",["WatchTransit","transport",49],["WatchTransit","report",56],["WatchFarCode","fixed_count",39]],
  counted:["How the routes meet",
    "Every 60 ticks the two fronts close by seven blocks. On a true gate result both routes deliver state 1. A false result gives state 0 on the short route or 2 on the long one. The short route has time for two swaps that undo each other.",
    "The shared program maps the chosen state to 1 and the others to 0. A final 1 triggers 00101011 at sites −6 through 1 every 17 ticks. A final 0 keeps the detector silent forever. The count is consumed during this run.",
    "The routes use 7(N + 1) + 2 and 7(N + 8) + 3 blocks. The difference costs 7 × 60 + 12 ticks. Two commands cost 432 ticks and occupy 652 sites. At 60N + 564 the registers coincide in space and time. One diagnostic change during the crossing reverses the bit delivered to the register.",
    "COUNTED",["CountedMachine","common",24],["CountedBalance","checkpoint",89],["CountedMachine","automatic",90],["CountedProbe","diagnostic",39]],
  remote:["Write twice, then wait",
    "The first two reads occur at 35 and 307. At 544 the results are stored far apart. The ten following samples return zero for all four inputs. The read at 3,299 tells whether P and Q match.",
    "The comparison starts from 00 and changes just one stored record. This reverses the final XNOR. Repeating the read at the original station for an unbounded succession of more distant records remains open.",
    "A 26-cell word on −25 through 0 identifies the phase. Site 1 supplies its last bit. The two records at 510 and 238 can be replaced independently on the 00 run. The answer travels onward in complemented form at ticks 3328 + 10i for i from 0 to 20.",
    "QUAD_REMOTE",["Quad/RemoteGate","Pair.autonomous",77],["Quad/RemoteGate","Pair.remote",71],["Quad/RemotePair","Pair.changed",75]],
  quad:["A stationary AND test",
    "The initial seed ends at site 21. By tick 1,088, site 26 contains the complement of the first answer. The old register and this fresh site determine the new answer.",
    "The 27-cell detector is monitored at every tick. In the early comparison the detector can also report at tick 579. The later comparison changes only the fresh input to the AND.",
    "A complete 272-tick operation restores the left controller and rewrites the full right word. At the fourth return, replacing sites 3 and 26 by NOT old and data gives old AND data at site 1 after 35 ticks.",
    "QUAD_STATION",["Quad/Fresh","Fresh.fresh",106],["Quad/Feedback","Station.delivered",105],["Quad/Growth","Compact.injective",48]],
  radial:["Select one of two distant records",
    "The address E = NOR(P,Q) selects A on one and B on zero. By tick 346 the chosen bit sits at site 4 beside zero. The NOR writes its complement at site 3 one tick later.",
    "The same controller continues indefinitely. At least every two visits it copies a complemented neighbor to the following gate. The proof of selection between A and B covers one addressed read.",
    "Visit k starts at tick 173k on sites k + 1 and k + 2. The gate’s answer travels through 15 intermediate positions. Independent changes to the second operand demonstrate the transfer at all low-first-bit visits.",
    "RADIAL_MUX",["Quad/RadialMux","Mux.autonomous",163],["Quad/RadialMux","Mux.override",168],["Quad/RadialTransfer","Ready.recurring",86]],
  pace:["When the data controls the clock",
    "Two truth tables choose the first marked pair of operands. These two bits immediately enter a NAND. On a transfer, a change to one stored bit forces the shorter or longer wait.",
    "The clock runs for arbitrarily many instructions. The longer tag gives a way to recognize the two programmed results without counting clock pulses. Later tags may also occur.",
    "The marker 00101010 on sites −6 through 1 starts a gate on 3 and 4. A tagged gate also shows 0 P Q 1 (P XOR Q) (NOT P) (NOT Q) at 2 through 8. The first tag occurs by tick 117. All 256 program choices are checked.",
    "QUICK_DISPATCH",["QuickDispatchLayout","Dispatch.computer",50],["QuickPace","Pace.control",184],["QuickPaceRun","Pace.hits",52]],
  timed:["The schedule lives on the left",
    "Bits at sites 50, 92 and 134 provide A, B and C. The timer uses the requested date alone. Through that date the computation on the right agrees with the running processor.",
    "Sites −7 and −6 read 01 exactly once. Site 9 supplies the reported bit. After that tick a permanent one at site −7 rules out both patterns.",
    "At tick 27 + 8n the 17-cell pattern is 0100001101100011 followed by the answer. The proof covers arbitrary n and arbitrary additional input bits.",
    "QUICK_PRIORITY",["QuickTimedCode","Timed.unique",93],["QuickTimedGate","Timed.functions",11],["QuickTimedCode","Timed.exclusive",105]],
  transit:["One orbit visits every short state",
    "The initial row contains 3,685 bits from an 11-bit shift register. The moving reader sees a new word at many ticks. The count tracks distinct words, including the starting one.",
    "Coverage at every finite width would give every permitted operation on finite registers. The nine-bit calculation proves one width. A growing computation that chooses its own operations would still be needed.",
    "The shift register appends v[i] XOR (v[i+1] OR v[i+2]). Its 1,839-step cycle is sampled every 11 shifts. Lean checks the cycle and the equivalence between arbitrary-width coverage and physical register actions.",
    "TRANSITIVITY",["TransitNine","Nine.states",50],["TransitCatalog","Transit.physical_iff_catalog",179]],
  switch:["Four digits per record",
    "The digits F C D E set a one-input gate, an old high and low bit and the final XOR bit. For F = 0, 1, 2 or 3, the side input Z is respectively zero, NOT X, X or one.",
    "On the four example records a change to just the first second-write result changes every later address. An indefinitely repeated 1001 tail follows the finite program. The flip is available when the first triple is nonzero.",
    "At tick 16k + 11 the triple is A = D XOR NOT X, B = C XOR X, Z = F(X). The next tick writes U = A XOR (B OR Z). Four ticks later X becomes E XOR (if B then A else Z) on the ordinary run.",
    "SWITCH_CHAIN",["SwitchRewrite","Mid.rewritten",79],["SwitchChain","Switch.steered",33],["SwitchChain","Switch.one_site",60]],
  contact:["A delayed controlled flip",
    "A ray is a path moving one site right per tick. The same ray carries both writes. X crosses the gap while information about D and H remains recoverable.",
    "Replacing F alone changes the second write. With no edit the two updates combine to flip D precisely when both X and H are one. The large delay is fixed for this example.",
    "The target occupies site t − 25,736. At t = 25 it holds F = D XOR H. At 18,005 the new value is F XOR ((NOT X) AND H). Separate comparisons allow both late controls to change.",
    "MINI_CONTACT",["MiniReuse","Contact.late",37],["MiniArchive","Contact.delayed_use",73],["MiniContacts","Contact.together",54]],
  ripple:["Eight states on the same three paths",
    "Only the three inputs change in the initial row. A cycle of 256 ticks returns those same paths in a new state. One of the updates depends on two of the old bits.",
    "After eight visits the three bits return to their original state. These are the first three cells used by the longer chain of controlled flips.",
    "Follow rays −18, −20 and −21. Each pass sends A to NOT A, B to B XOR NOT A and C to C XOR ((NOT A) AND B). Independent replacement at any return is allowed.",
    "DYADIC_CHAIN",["DyadicCore","Core.update",117],["DyadicCore","Core.replace",132]],
  dyadic:["The link is a physical cell",
    "Each gate updates Z using two control bits. The formula can invert either input or the result. When a gate finishes, that Z is already in place as X for the following gate.",
    "Any finite list of operand pairs occurs for some launch time on one orbit. The observation time selects the list. It is still open how a running program would choose those inputs for itself.",
    "At launch m the first gate starts at 12 + 256m. Durations are 256, 1,024 and 4,096 ticks. Four calibration phases determine each gate’s polarity. The proof continues this schedule to arbitrary depth.",
    "DYADIC_CHAIN",["DyadicLink","first_handoff",120],["DyadicChain","every_record",103],["DyadicProgram","Runs.physical",67]],
  unary:["What counts as a unit?",
    "Starting at site 1, count consecutive copies of 0100110. The first different group starts the payload. Every four ticks a one at the start of the payload takes away one block. A zero allows up to three new blocks.",
    "The two fixed cells at 0 and 1 report when subtraction would go below zero. With the same payload 517720, any starting count of four or more eventually reaches a condition that stays silent forever.",
    "B(x) = 50 + 128x adds one unit. For an even payload the four-tick map W satisfies W(B(x)) = B(W(x)). For odd x, W(B(x)) starts with the seven-bit integer 90. The count theorem covers every finite initial word.",
    "WATCH_UNARY",["WatchCounter","Edge.correct",77],["WatchExcursion","Edge.threshold",75],["WatchScale","Edge.scale",35]],
  policy:["Two gates share the same inputs",
    "The count first increases by one. By tick 120 a high G has consumed two units. A low G leaves the extra unit in place. A high G at initial count zero instead reports before tick 120.",
    "Every combination of the two truth tables works. The circuit settles into a repeating output after one programmed update. We still need a way for the result to program the following update.",
    "For starting count d put k = d − G. At ticks 125 + 8j the cell at 7 + 7k selects either 3 + 7k or 8 + 7k for H. Data 140 places beyond the initial payload start can vary freely.",
    "WATCH_UNARY",["WatchPolicy","Policy.update",79],["WatchPolicy","Policy.decision",97],["WatchLane","Policy.signals",41]],
  handoff:["Release the updated count",
    "A period-155 controller waits until tick 160. If H is high, a count of zero reports at 182 and a count of two reports at 205. A low H passes the count to site 2 at tick 205.",
    "A one at site 2 means two blocks survived. The next instruction computes NAND with 1. This reads the distinction between zero and two from a starting count of one. A reusable test on arbitrary counts remains open.",
    "The general release tick is T = 120 + 8n. On a miss, site 2 receives 1 − G at T + 45. The proof allows any finite continuation of NAND, clear and test instructions.",
    "WATCH_UNARY",["WatchResume","Policy.consume",42],["WatchResume","Policy.schedule",106],["WatchUnaryCode","Policy.left_code",56]],
  counterflip:["An independent control bit",
    "The two gates agree on the ordinary row. Changing only the selected bit at tick 138 reverses the second result. The next command is a clear, so a missed report leads to permanent silence.",
    "Use a pair with XOR zero and another with XOR one. In one direction the edit triggers an earlier report. In the other it removes every report.",
    "At time 122 + 8r before release, the comparison changes site 2 for zero blocks or 16 for two blocks. The proof permits an arbitrary number of pairs before and after this edit.",
    "WATCH_UNARY",["WatchUnaryChange","Policy.reverse",33],["WatchResume","Policy.resume",33]],
  dualread:["Two independent results survive a clear",
    "The first decoder returns Q and R at sites 2 and 10. After another clear, sites 64 and 100 carry the same pair. The second decoder can compute any of 16 gates from them.",
    "R is still available at the output. The two input pulses and the choice of gate were supplied at initialization. Extending the chain needs a reusable source of new operands.",
    "The first 36 cells from site 1 are fixed at tick 5,700. The truth-table index of the second decoder is Q + 2R. A positive result gives the first 01 at tick 6,001.",
    "WATCH_DUAL",["WatchSlots","Dual.reachable",76],["WatchDual","Dual.replace",67],["WatchTwin","Dual.report_at",47]],
  third:["Use a result in a new write",
    "Site 2 holds A XOR B at tick 5,600. A third operand reaches site −5 on that same tick. The register receives their NAND 100 ticks later.",
    "After a clear, records of Q, R and the new NAND coexist on the same row. The requested function of Q and C returns to the accumulator for the final test.",
    "At tick 5,800 the sites 203, 242 and 86 hold Q, R and NAND(Q,C). Gates 3 and 6 finish at tick 6,200 and the others at 6,100. A one gives the first report on the following tick.",
    "WATCH_DUAL",["WatchThird","Third.midway",70],["WatchThird","Third.evaluate",59]],
  drive:["A separate test for each operand",
    "The fixed gate computes Q AND NOT R at tick 6,000. With A = 1 and B = 0, the pair entering the decoder is 10. Either individual bit change turns the result from one to zero.",
    "The ordinary and edited runs have identical initial rows. The diagnostic changes only the chosen site. Every subsequent tick uses Rule 30.",
    "Change only site 2 for Q or site 10 for R after tick 5,600. The physical truth table holds for the original state and for either single change. The early test yields the first 01 at 6,001 or permanent silence.",
    "WATCH_DUAL",["WatchDrive","Drive.use",42],["WatchDrive","Drive.consequence",75]],
  bankroute:["Read a pair and reuse the address",
    "The first decoder puts Q = A XOR B and M = NOT A in two sites. M selects which site toggles. Each pair of reads shows NOT Q and then Q.",
    "After the delay a one in Q triggers a report. On zero, the selector appears at site 2. NAND with 1 writes its complement and the next test uses that answer.",
    "Let T = 6000 + 8n. The selected location is site 3 or 8. A positive Q reports at T + 26. On a miss the accumulator holds M at T + 50.",
    "WATCH_BANKS",["WatchBankTrack","Banks.decide_slots",37],["WatchBanks","Tagged.snapshot",79]],
  bankpoll:["Test the signal and its address",
    "For input AB, the stored signal is Q = A XOR B and its selector is M = NOT A. Site 7 holds M. The selected location alternates while the other stays high.",
    "The last program tests a gate of Q and M. All four combinations are reachable. A miss clears the accumulator. This example then enters permanent silence.",
    "Ticks 41 + 8n and 45 + 8n show NOT Q and Q. Site 3 carries the signal for M = 0 and site 8 for M = 1. The gate index is Q + 2M.",
    "WATCH_BANKS",["WatchBankPoll","Banks.poll_value",91],["WatchBankCase","Banks.verdict_at",72]],
  bankflip:["Hold a change through repeated reads",
    "Inputs 00 select site 8. The comparison changes its bit after tick 41. The next sample at tick 45 and every following pair up to release use the changed value.",
    "A finite delay ends with a test and clear. The separate repeating background in the proof preserves the reversed signal indefinitely.",
    "At release T = 40 + 8n the changed Q triggers a report at T + 26. Otherwise the selector reaches site 2 and the clear leaves the detector permanently silent.",
    "WATCH_BANKS",["WatchRetention","Patch.retained",42],["WatchRetention","Patch.decision_changes",77]],
  compose:["The sum becomes a carry input",
    "For 6/2/A the first gate computes A XOR B. The second tests A AND NOT V, where V is the captured sum. That is exactly the carry bit. For input 11 the reports occur at 60 and 140.",
    "The clock patch has the same length for all four inputs of a program. It gives the circuit time to finish, then prevents every later report. Extending the program while it runs remains open.",
    "The two patterns on sites −6 through 8 are 101010111001011 and 101010111011100. Four ticks after the first report its bit reaches site 2. Supplying either V here yields H(A,V) or H(B,V) as the only further report. Lean covers all 512 programs and both values at the handoff.",
    "QUICK_COMPOSITION",["QuickComposition","Code.composition",18],["QuickDependent","Label.circuit",49],["QuickComposition","Code.apart",44]],
  outputs:["Read two bits in sequence",
    "For 6/8 the transfer at number 12 carries XOR and number 13 carries AND. These are the low and high bits of the sum. Earlier transfers still happen. The reader counts them to find the two answers.",
    "Every transfer passes site 4 to site 2 in four ticks. The first of these carries input B. The diagnostic changes only this captured bit. The second transfer gives NAND before either selected result.",
    "A transfer begins when sites −6 through 3 read 1010101110 and site 4 or 5 is high. Every block of 17 passes contains one. The first-return map is injective. A 23-bit program fixes both opcodes, independent of sites 2 and 8.",
    "QUICK_RETURN",["QuickPair","Pair.computer",40],["QuickPair","Pair.diagnostic",62],["QuickStop","Return.correct",43]],
  travelpair:["The last two values of X",
    "The initial bits at 175 and 177 appear at 0 and 34 after 687 ticks. Each N uses both registers and writes the pair NAND(X,Y), X. A T keeps X and flips Y. The control cell is 29 sites left of X.",
    "With N alone the state 11 becomes 01, then 10, then 11. The handoff repeats forever on the proved periodic background, with just two registers. The player prepares the finite row for your selected number of commands.",
    "For a pure NAND loop, X is at −403n and Y at −403n + 34 on tick 687 + 1560n. Toggle takes 195 ticks and moves 48 sites left. Each register is a literal cell.",
    "TRAVELING_PAIR",["PairComputer","Launch.feedback",41],["PairComputer","Launch.orbit",20],["PairComputer","Launch.common",81]],
  frontnor:["From a fresh bit to the next NOR",
    "The state and the incoming bit form OR after 780 ticks. The complement appears 1,170 ticks later. That complement is already in place for the next OR.",
    "The player compiles enough cells for the finite word shown. The proof also covers a chain supplied forever, with a repeating background for a repeating input stream. The loop carries a single computed bit.",
    "At tick 1943 + 1950n, read the state at j = −513 − 518n and the operand at j − 2. The OR reaches j − 211. The NOR reaches j − 518.",
    "TRAVELING_NOR",["PulseComputer","Launch.feedback",35],["PulseComputer","Launch.orbit",21]],
  recall:["Sixteen answers in one row",
    "The initial data word occupies sites 2 through 16. The first two instructions write NAND results at site 2, then a clear writes zero. At tick 300 all four input choices agree everywhere through site 36. The answers lie beyond the old word.",
    "For AND on 11 the first report arrives at tick 626. In a diagnostic copy, changing only the bit at site 70 makes the detector silent forever. Choosing a different gate changes the number of four-tick passes after the clear.",
    "For gate g take bit A + 2B of its truth table. At tick 300 this equals the bit at the indicated site. Inverting that one bit reverses the eventual report on the encoded rows. The proof covers the whole infinite future on a negative case.",
    "WATCH_STORE",["WatchForcing","Recall.read_back",53],["WatchValues","Recall.simultaneous",33]],
  reload:["From storage to the next instruction",
    "At tick 2,694 the entire row through site 32 has lost the distinction between the four input pairs. Sixteen separate sites from 33 to 88 hold the answers. A 206-tick decoder brings the chosen value to site 2.",
    "At 2,900 that value meets C at site −5. At 3,000 the new result is back in the register. A one reports at 3,001. A zero leads to permanent silence. The gate and all three input bits are chosen before the run.",
    "Q(2900) = g(A,B) and Q(3000) = NAND(Q(2900), C). The load works from any finite right word, with arbitrary remaining commands. The proof identifies equal values at the archive and register. The single-cell intervention in After a clear uses a separate decoder.",
    "WATCH_LOAD",["WatchWrite","Replay.write_back",20],["WatchWrite","Replay.terminal",48]],
  tasks:["A finite sequence with early exit",
    "A load takes 2,900 ticks. A digit computes NAND with the current bit. A dash clears. A question mark reports one tick later if the bit is one. All ordinary steps that continue take 100 ticks. A final test is automatic.",
    "In the example XOR on 10 gives one, so NAND with one gives zero and the test lets the program continue. AND on 11 then gives one. Try changing the first load to 611 to exit at the earlier test.",
    "If k is the accumulated cost in units of 100 ticks before the first successful test, the first 01 occurs at 100k + 1. If every test fails, the detector stays silent forever. The fixed period-155 wall is shared by all programs. Each load uses new literal operands.",
    "WATCH_LOAD",["WatchBatch","Replay.timing",97],["WatchBatch","Replay.wall",121]],
  storecmd:["The accumulator and its history",
    "Site 2 starts high. The input to each NAND sits at −5 at the start of the instruction. A zero input sets the accumulator to one. A one input toggles it. The only way to stop early is a test on one.",
    "Watch sites 0 and 1 for 01. A final test is implicit. Even a clear leaves information in the growing right word. Knowing how many full steps ran lets us recover the original word and those commands.",
    "Every silent instruction restores the remaining program. The right word gains 100 bits per completed operation for this seed. The history theorem proves uniqueness given the right word and the step count.",
    "WATCH_STORE",["WatchScan","Store.exact_time",74],["WatchHistory","Store.recover",163]],
  select:["A pass count is an opcode",
    "Sites 15 and 54 supply A and B. All 16 choices have the same right side for given inputs. The initial program on the left determines when the four-tick passes give way to alternating six- and four-tick passes.",
    "At tick 20, site 35 holds XOR. If only A changes, this is the only different site anywhere on the row at that tick. Gate 5 uses 25 passes. Its answer is NOT A, even though changing B can change the report time.",
    "The input is 0x220AB6 with A in bit 13 and B in bit 52 of the word starting at site 2. The proof checks a first report for each true entry, or arrival in a closed silent set. All bits above the low 1,024 may vary.",
    "WATCH_PROGRAM",["WatchSelect","Select.evaluate",127],["WatchSelect","Select.literal",144]],

  quick:["When does a bit actually move?",
    "Q occupies sites 1 and 2. A, B and C occupy 3, 4 and 5. If Q is one, A is zero and B or C is one, site 4 passes its bit to site 2 in four ticks. Four ticks later both copies of Q hold that bit.",
    "The default row waits 16 rounds before the first transfer. Flip site 2 at tick 132 to change the answer at 136. In the ordinary run three ones at tick 134 signal a high sum. Three zeros at 135 announce the next zero register.",
    "Q′ = NAND(Q, ¬A ∧ ¬B ∧ C). At offset 6 the sum signal is Q ∧ (A XOR (B ∨ C)). Lean rules out 17 consecutive rounds without a transfer and nine consecutive high sums. Both bounds are tight. A recurring transfer need not trigger the zero alarm.",
    "QUICK_ACTIVITY",["QuickTransfer","Ready.recurring",124],["QuickActivity","Quick.sharp",123]],
  gate8:["A reusable result",
    "A and B start at 22 and 23. A separate bit C starts at 5. The chosen gate result appears at both sites 1 and 2 at tick 64. The three neighboring cells provide the next operand.",
    "A 000 at sites 0 through 2 at tick 63 means the gate returned zero. The same detector at 71 reports the zero case for the second answer. The two cells are ready again at tick 72.",
    "Let v be bit A + 2B of the opcode. Q(64) = v and Q(72) = ¬(v ∧ C). The proof allows an arbitrary suffix above bit 68. Arbitrary continuations are not automatically valid new gate blocks.",
    "QUICK_CLOCK",["QuickProgram","Program.output",100],["QuickProgram","Program.reuse",121]],
  chain8:["One register, two results",
    "The first NAND consumes A and B. The next uses its result and C. Both operations occupy the same pair of register cells. The second answer overwrites the first.",
    "The detector reads 000 at sites 0 to 2 exactly when a zero is about to appear. In the first 32 ticks the only possible alarms are at 23 for the first answer or 31 for the second.",
    "Set bits 4, 11 and 16 of the prepared right word to A, B and ¬C. The clock gives Q(24) = NAND(A,B) and Q(32) = NAND(Q(24),C). These equalities hold independently of the higher suffix.",
    "QUICK_CLOCK",["QuickChain","Chain.result",74],["QuickChain","Chain.signals",92]],
  beacon:["One choice with a lasting effect",
    "A true answer activates the west clock at site 8. A false answer puts the east clock at 15 in charge. From tick 57 the selected clock advances its own register every eight ticks.",
    "Both detectors run from tick zero. On the selected side a high sum keeps returning. The other detector never matches, even during startup. The decision is permanent in this layout.",
    "The west beacon is 00111 at sites 5 through 9. The east beacon is 0011011000111 at sites 4 through 16. Every block of 17 rounds has a transfer that forces a high sum. The theorem allows an arbitrary extra finite suffix.",
    "QUICK_CHOICE",["QuickDecision","Decision.recurring",149],["QuickChoice","Decision.reuse",55]],
  schedule:["The first eight rounds are programmable",
    "The compiler chooses one of 256 initial patterns for sites 5 through 17. Each decision is taken six ticks into a 373-tick cycle. The controller reads the changed row again on its next pass.",
    "Choose a different sequence. The left background and the controller are identical in all 256 runs. This proves that any eight decisions are possible. It leaves arbitrary lengths open.",
    "The target bits are indexed least significant first. At tick 373k + 6 the 381-cell detector matches exactly for a requested one, for k from 0 to 7. All intervening detector phases are checked.",
    "SENSOR_SYNTH",["SensorRescan","Rescan.prescribed",49],["SensorRescan","Rescan.reports",34]],
  adder:["A sum followed by the original bits",
    "Only sites 5,656 and 5,696 vary. At tick 23,505 the detector gives A XOR B. At 23,878 it gives A AND B. Together they encode the sum, with the low bit first.",
    "The controller keeps reading. It reports B separately on round 68 and A on round 69. That is evidence of preserved information after arithmetic. The layout is designed for this finite sequence of operations.",
    "Rounds 0 to 62 all read zero. The next nine samples are XOR, AND, NAND, ¬A, NOR, B, A, A, ¬A. For all four input choices the 381-site detector agrees at every tick up to 26,855.",
    "SENSOR_SYNTH",["SensorAdder","Adder.adder",115],["SensorAdder","Adder.reports",94]],
  front:["A fresh destination every time",
    "At each arrival the unmodified background bit would be zero. Until that tick the whole region at and to the left of the target had followed the original periodic background. A zero answer leaves that site unchanged.",
    "The same two inputs also affect a bank moving to the right. This replay first shows two writes in that bank, then follows the leading edge to the left. The repeated answers are copies of a single gate value.",
    "At all n ≥ 0, site −522 − 96n at tick 1990 + 390n equals the selected gate. The earlier samples at 1941 + 390n use a moving coordinate. The proof checks the front by induction over a 390-tick return.",
    "TRAVELING_NAND",["FrontAbsolute","Gate.new_site",143],["FrontAbsolute","Gate.schedule",114]],
  live:["Use a bit to choose where to look",
    "The first state bit chooses one of two sites. Its selected value determines where the next read takes place. Two swaps put the input pair back together. Eleven more operations realize the map specified by four digits.",
    "The table 2330 maps 00 to 10, 01 and 10 to 11, and 11 to 00. Those are NAND and XOR. Repeating this table keeps processing the same two-bit state. Any sequence of tables can be specified in advance.",
    "There are 4⁴ = 256 functions on the four states. For round n start at t = 1950n, j = −1170n. The two reads occur at t + 5 and t + 155. With 2330 repeated, changing one selected bit changes every later pair.",
    "LIVE_FEEDBACK",["Crossing/EchoMachine","Live.verified",123],["Crossing/EchoFeedback","Feedback.permanent",96]],
  twin:["Two ways to read the same gate",
    "The first NAND produces G. Each command supplies a control C and old target Z. At the first visit three cells contain C, G, Z. Four ticks later they contain the equality test C = G, the same G and the same Z.",
    "Either input pair has the same NAND. Its result toggles Z when it is one. The changed bit becomes G for the next instruction 676 ticks later. After the last command the machine keeps running on 10.",
    "F = Z XOR NAND(C,G). The two input visits are at offsets 47 and 51. The write is at offset 65. The causal theorem relates changing just this cell to every subsequent visit, up to the next command with C = 0.",
    "TWIN_NAND",["RecurrentTwinClock","Twin.transfers",61],["RecurrentTwinCausal","Twin.target_change",31]],
  target:["A target bit already in the row",
    "Read each pair as B followed by D. B is a control and D is an independently supplied target. When both X and B are one, the target flips. Otherwise its old value survives.",
    "The same target moves one site right per tick. Read its old value twice, then its new value and the next gate’s incoming operand. Flip a single write in the comparison run to check this transfer.",
    "For step k start at t = 2 + 330k and j = −2 − 152k. D is at j − 228 at offset 228, and j − 145 at offset 311. The bit at j − 144 at offset 312 becomes the operand at j − 152 at offset 330.",
    "PACKET_TARGET",["PacketTargetFlow","Stage.after",103],["PacketTargetRun","Packets.stageAt",67]],
  supply:["A cycle of old targets",
    "The same pair sequence repeats indefinitely. B = 0 forces the next bit to D. When B = 1, D = 0 copies X and D = 1 inverts it. Each output becomes the next input.",
    "Try a cycle with no zero control. Flipping the first written bit reverses every later result. A zero control breaks this dependence. The periodic left tail can depend on the cycle. Both initial values of X share it.",
    "At every k the step starts at t = 330k, j = −2 − 152k. The result at offset 312 is the physical input to the next stage. The replay compiles the part of the periodic continuation inside its viewing cone.",
    "PACKET_SUPPLY",["PacketSupplyRead","Supply.records",41],["PacketSupplyRead","Supply.reversed",69]],
  mini:["The short write cycle",
    "The record BD supplies an enable B and a target D. The gate writes D XOR (X AND B). Its output becomes X for the next record. Follow a single target through three cells on the same right-moving path.",
    "Every program uses the same periodic background. After the finite list, 11 repeats, so the running bit alternates. This is an indefinitely reusable one-bit state. Choosing arbitrary future records based on past writes remains open.",
    "At t = 28k and j = −2 − 12k, observe D at j − 5 after nine ticks. The new target at j − 4 one tick later becomes the operand at j − 12 after 28 ticks. The common left period has 11,510 cells.",
    "MINI",["MiniPhysical","Mini.events",55],["MiniChange","Mini.changed",34],["MiniLoad","Mini.replacement",25]],
};


const inspect=(title,text,rows)=>`<h2>${title}</h2><p>${text}</p><div class="revisit-list">${
  rows.map(([t,k,v])=>`<button data-revisit="${t}"><span>${k}</span><b>${v}</b><small>t ${t.toLocaleString("en-US")}</small></button>`).join("")
}</div>`;
const link=(mode,word,state,t,title,sub)=>`<a href="#circuits?demo=growth&mode=${mode}&word=${encodeURIComponent(word)}&state=${state}&t=${t}"><span>${title}</span><b>${sub}</b><small>t ${t}</small></a>`;

export function controllerTimeline(s){
  if(Object.hasOwn(haltNotes,s.mode))return haltTimeline(s,link);
  if(s.stopcell)return '<h2>Change one input bit</h2><div class="revisit-list">'+
    link("stopcell","0",0,264,"A turn at site 69","Turn")+
    link("stopcell","1",0,264,"Same place and time","Continue")+
    link("stopcell","0",0,485,"The first completed match","Signal")+
    link("stopcell","1",0,485,"The final sample is high","Quiet")+"</div>";
  if(s.siren)return '<h2>Compare four outputs</h2><div class="revisit-list">'+
    link("siren","-",0,33,"A low on the empty tape","Ignore")+
    link("siren","-",0,513,"The empty output","High")+
    link("siren","0000",0,75265,"Encoded zero","High")+
    link("siren","1000",0,75265,"Encoded one","High")+
    link("siren","0110",0,79873,"The reserved flag","Low")+"</div>";
  if(s.bell)return '<h2>Compare the same gate</h2><div class="revisit-list">'+
    link("bell","1",0,65,"A pulse between commands","Ignore")+
    link("bell","-",0,97,"A pulse on the empty tape","Ignore")+
    link("bell","0",0,97,"No new symbol","Low")+
    link("bell","1",0,800,"The old one is gone","Pop")+
    link("bell","1",0,1671969,"The written one returns","Mark")+"</div>";
  if(s.qcontact)return '<h2>Follow the returning bit</h2><div class="revisit-list">'+
    link("qcontact","1",0,3648,"Read a generated one","Probe")+
    link("qcontact","0",0,5824,"Capture on input 0","High")+
    link("qcontact","1",0,5824,"Capture on input 1","Low")+
    link("qcontact","0",0,134155,"The first 01","Alarm")+
    link("qcontact","1",0,134214,"No future 01","Silent")+"</div>";
  if(s.tagmark)return '<h2>Check the same physical cell</h2><div class="revisit-list">'+
    link("tagmark","001",0,32,"Site 151 lights early","Ignore")+
    link("tagmark","000",0,1632,"Third instruction on 000","Zero")+
    link("tagmark","000",0,4704,"Site 4,823 on 000","Ignore")+
    link("tagmark","001",0,4704,"Site 4,823 on 001","Mark")+"</div>";
  if(s.tagqueue)return '<h2>Follow a surviving zero</h2><div class="revisit-list">'+
    link("tagqueue","10",1,256,"Remember 31 cells","Head 1")+
    link("tagqueue","10",1,65792,"The saved band returns","Tape 00")+
    link("tagqueue","10",1,71936,"Read the surviving zero","Tape 0")+
    link("tagqueue","10",1,121088,"Read the appended zero","Empty")+
    link("tagqueue","10",1,514304,"Confirm at a command boundary","Halt")+"</div>";
  if(s.tide)return '<h2>Three different widths</h2><div class="revisit-list">'+
    link("tide","1/1101",1,67,"Remote one","Keep")+
    link("tide","1/0101",0,67,"Two zeros","Lose 1")+
    link("tide","1/1101",0,67,"Zero then one","Lose 2")+"</div>";
  if(s.walk)return inspect("One write, two scans","Flip the write and compare the destination at the final checkpoint below.",
    [2,98,120,144].map(t=>{const e=s.events[s.index(t)];return [t,e.label,e.value];}));
  if(s.slots)return '<h2>Same sites, different writes</h2><div class="revisit-list">'+
    link("slots","0",0,50,"Occupy slot one","Zero")+
    link("slots","0",0,141,"Continue past slot one","Zero")+
    link("reclaim","1",0,50,"Release slot one","One")+
    link("reclaim","1",0,141,"Stop at slot one","One")+"</div>";
  if(s.threegate)return '<h2>Change one input site</h2><div class="revisit-list">'+
    link("threegate","101/256",0,1330,"Site 257 starts at zero","R = 0")+
    link("threegate","101/256",1,1330,"Site 257 starts at one","R = 1")+
    link("threegate","101/16384",0,104076,"Site 16,385 starts at zero","R = 0")+
    link("threegate","101/16384",1,104076,"Site 16,385 starts at one","R = 1")+"</div>";
  if(s.equity)return '<h2>One more short visit</h2><div class="revisit-list">'+
    link("equity","1/0",0,1081,"Probe the operand on 01","Zero")+
    link("equity","1/0",0,3912,"Read after the smaller gain","2 / 2")+
    link("equity","1/0",1,3912,"Read after the larger gain","3 / 2")+
    link("equity","1/0",1,3958,"Test again 46 ticks later","3 / 3")+"</div>";
  if(s.sweepReturn?.trit)return '<h2>Check site 12,485</h2><div class="revisit-list">'+
    link("tritloop","0/2",0,12512,"Enter with X = 0","Decrement")+
    link("tritloop","2/2",0,12512,"Enter with X = 2","Reload")+"</div>";
  if(s.sweepReturn)return '<h2>Follow record 4</h2><div class="revisit-list">'+
    link("sweepread","1/2",0,15904,"The first write","One")+
    link("sweepread","1/2",0,33312,"Address 3 reads a one","Stop")+
    link("sweepread","5/6",0,33312,"Address 3 reads a zero","Continue")+"</div>";
  if(s.renew)return '<h2>Which amount increases first?</h2><div class="revisit-list">'+
    link("renew","129/130",0,8,"U goes first","130 / 130")+
    link("renew","129/130",1,8,"V goes first","129 / 131")+
    link("renew","129/130",0,2089,"Compare after increasing U","Write 11")+
    link("renew","257/130",0,2089,"Same parities, longer gap","Write 00")+"</div>";
  if(s.balances)return '<h2>Change only the initial B</h2><div class="revisit-list">'+
    link("balances","3/2/6/5",0,1493,"A tie after the increment","Choose V")+
    link("balances","3/2/6/5",0,3584,"Compare 6 with 4","Write 00")+
    link("balances","3/4/6/5",0,1493,"The same parity, a longer gap","Choose U")+
    link("balances","3/4/6/5",0,3584,"Compare 5 with 5","Write 11")+"</div>";
  if(s.gray)return '<h2>Where does the scan stop?</h2><div class="revisit-list">'+
    link("gray","0/0",0,224,"The changed X0 selects Y0","Stop")+
    link("gray","1/1",0,480,"The changed X0 passes Y0","Continue")+
    link("gray","2/0",0,12544,"Wait for Y1 to reach X2","Stop")+"</div>";
  if(s.deck)return '<h2>After the register clears</h2><div class="revisit-list">'+
    link("deck","10/111/01",0,220,"Read the skipped value","0")+
    link("deck","10/111/01",0,416,"Read the original selection","1")+
    link("deck","10/111/01",0,832,"Pass all three tests","Report")+
    link("deck","10/101/01",0,832,"A zero changes the destination","Silent")+"</div>";
  if(s.listener)return '<h2>Two traces, one word</h2><div class="revisit-list">'+
    link("listen","10110",0,11,"Start Z low","Phase 21")+
    link("listen","10110",1,11,"Start Z high","Phase 21")+
    link("listen","10101100",0,12,"Resolve eight digits in stages","Follow Z")+"</div>";
  if(s.writeback)return '<h2>Follow the unedited run</h2><div class="revisit-list">'+
    link("writeback","10",1,11,"Watch the NAND gate","Two copies")+
    link("writeback","10",0,22,"Read the new memory","One")+
    link("writeback","11",0,44,"Change B and reset again","Match")+
    link("writeback","10",0,351,"Compare the two fixed sites","First report")+"</div>";
  if(s.quad)return '<h2>From one record to four returns</h2><p>Start with the reset. Then follow the hidden bits back into the stationary gate. Every link runs the actual row.</p><div class="revisit-list">'+
    link("quadops","01234567/19",1,4352,"Eight instructions, twice","Two passes")+
    link("quadlag","39",0,4080,"Select a distant record","Site 2,701")+
    link("quadrecall","1",0,3816,"Look past twelve reads","One bit")+
    link("quadpair","10",0,18504,"Inspect five joint answers","Two bits")+
    link("cascade","11",0,78336,"Try flipping the first record","Four returns")+"</div>";
  if(s.repeat||["sampler","cues","journey","lasting"].includes(s.mode))
    return '<h2>What can a single bit do?</h2><div class="revisit-list">'+
    link("cues","00",0,31,"Wait for the second cue","NAND")+
    link("sampler","110",0,108,"Change the next NOR","54 ticks per round")+
    link("speednand","51",1,630,"Let speed carry a result","NAND loop")+
    link("vault","01",0,1496,"Watch a bit survive reset","Side storage")+
    link("journey","0I/1S",1,15900,"Invert and send again","Site 149")+
    link("lasting","24",0,234,"See both polarities","24 samples")+"</div>";

  if(s.duet)return '<h2>Four programs to try</h2><p>Two cells encode a number from zero through three. Use the same cells as two Boolean variables, or as the state of a finite automaton.</p><div class="revisit-list">'+
    link("dfa","00101",0,15350,"The last bit completes 101","State 3")+
    link("dfa","00100",0,18390,"Change just the final letter","Reject")+
    link("dfa","0213/1023/1/110",0,12310,"Binary multiple of three","Accept")+
    link("duetgates","86/3A/76",3,9270,"Program six gates","Three paired writes")+
    link("duetloop","3A",2,3310,"Run a four-state loop","Back to 2")+
    link("duetwatch","3A",2,16780,"Try Flip one cell","Silence or 01")+"</div>";

  if(s.writing)return '<h2>Build the computation</h2><p>All three examples put their answers at site 296. The input word and command tape are installed before the first tick.</p><div class="revisit-list">'+
    link("write","17/11SI",0,8855,"Sample, then invert","Watch the next read")+
    link("writegate","6",2,6221,"Write 1 and 0","XOR = 1")+
    link("gatepair","77",7,6221,"Two NANDs · first gate","X = 0")+
    link("gatepair","77",7,11489,"Use X and a new one","Y = 1")+
    link("gatepair","6D",4,11489,"XOR, then implication","Try Flip one cell")+"</div>";

  if(s.scanner)return '<h2>What changes on the next pass?</h2><p>The input begins at site 202. The scanner runs every 2,634 ticks. Select a program or compare two passes on input zero.</p><div class="revisit-list">'+
    link("scanraw","0/3",0,3587,"Read after one pass","Try Flip one cell")+
    link("scanner","010101010101",0,29927,"Alternate the result","Input 1,859")+
    link("scanner","000000000001",0,29927,"First report on pass 12","Input 19,449")+
    link("scanner","000000000000",0,31608,"Twelve quiet passes","Input 68,012")+"</div>";

  if(s.minus)return '<h2>Follow the same digits</h2><p>Each example starts with the least significant bit at site 24. The two longer runs use extra timing cells to delay the borrow.</p><div class="revisit-list">'+
    link("twopass","000001",0,1272,"Subtract twice","1 → 0 → 63")+
    link("fourpass","000011",0,1566,"Subtract four times","3 → 2 → 1 → 0 → 63")+
    link("fourpass","10110110",0,2214,"Eight digits","182 → 178")+"</div>";
  if(s.timing)return inspect(s.mode==="rhythm"?"Next visit":s.mode==="stagger"?"Three ticks per decision":"Two countdown speeds",
    s.mode==="rhythm"?"A fast path spends 36 ticks per block. On the slower path, Q and the two control cells decide the next delay. Follow the new Q into the next visit.":
    s.mode==="stagger"?"Each 30-tick crossing removes a block. The marker determines whether that change already happens in the first three ticks. The same choice affects the receiver.":
    "Each input spends 36 ticks per block on the fast path. On the slow path the receiver meets a positive count. Flip the AND and compare the same three times.",
    s.timing);

  if(s.mode==="junction")return '<h2>Three ways to reach the window</h2><p>Watch sites −1 to 7. These three inputs all take 4,141 ticks to reach their first report. Step four more ticks to read site 3.</p><div class="revisit-list">'+
    link("junction","1/2",0,4141,"Left arrives first","1 < 2")+
    link("junction","1/1",0,4141,"Arrive together","1 = 1")+
    link("junction","2/1",0,4141,"Right arrives first","2 > 1")+
    link("eqcounter","1/1/00101",0,4145,"Use the bit","Load 1")+"</div>";
  if(s.mode==="eqcounter")return '<h2>Change only the right input</h2><p>The program on the left works unchanged for every n at least k. The three-way comparison alone works for either order.</p><div class="revisit-list">'+
    link("eqcounter","1/1/00101",0,4983,"Equal distances","1 → 2 → 3")+
    link("eqcounter","1/2/00101",0,4983,"Right farther","0 → 0 → 0")+
    link("junction","2/1",0,4141,"Compare in reverse","2 > 1")+"</div>";
  if(s.mode==="port")return '<h2>Give the same code a different count</h2><p>Both examples use switch 1 and commands 00101. A diagnostic flip at the XOR exchanges the two outcomes.</p><div class="revisit-list">'+
    link("port","3/00101",1,671,"Start from 3","XOR = 1")+
    link("port","4/00101",1,671,"Start from 4","XOR = 0")+
    link("port","12/00101",0,2691,"Move the threshold","Compare with 12")+"</div>";

  if(s.digits)return inspect("Subtract from right to left",
    "At each step the incoming borrow changes one digit. That new digit then affects the outgoing borrow. Choose a row to inspect the high write.",
    s.digits.map(({t,old,carry,high,next},i)=>[t,"Digit "+(i+1)+" · "+old+" − "+carry,"Write "+high+" · next "+next]));
  if(s.visitsCompass)return '<h2>Recover an earlier count</h2><p>In the last two trials the same commands reset both counts at tick 820. Watch the old count reach a new XOR after the third command.</p><div class="revisit-list">'+
    link("compass","0/1001",0,2460,"Start from zero","Grow to 3")+
    link("compass","12/1101",0,2690,"Start from 12","100 → 1")+
    link("compass","13/1101",0,2690,"Start from 13","101 → 0")+"</div>";
  if(s.lengths)return '<h2>Change the left count</h2><p>The data count D is fixed. Compare it with the left count R. Equal lengths continue into the accumulator. Try adding /1?0-1? to the input to run a longer program.</p><div class="revisit-list">'+
    s.lengths.alternatives.map(([w,t,z])=>link(s.mode,w,s.state,t,"R = "+z,z===s.lengths.d?"Continue":"First 01")).join("")+"</div>";
  if(s.choices)return inspect("Read the selected option",
    "Choose 0, 1, 2 or 3 per instruction. The low bit of each digit is data D. The high bit is the answer for address 1. The answer for address 0 is the newly written B.",
    s.choices.map(({t,s,b,g,ans})=>[t,"A = "+s+" · B = "+b+" · G = "+g,"Next "+ans]));
  if(s.reports)return inspect("Before and after the report",
    "A detector compares the same fifteen cells at every tick. The last sample shows a NAND that has already used the answer twice.",
    s.events.map(e=>[e.tick,e.label,e.value]));

  if(s.route){
    const {program,ops,guard,stop,sync,padding,registers}=s.route;
    const state=registers.find(r=>!r.i).state;
    return inspect("Program the register",
      "Enter distance 0–16, a gate 0–F and an accepting state 0–2. Optionally add commands, as in 2/6/2/ABM. A swaps 0 and 1. B swaps 1 and 2. M maps 0 and 2 to 1, and 1 to 2.",
      [[sync,"Common start","State "+state],
        ...Array.from(ops,(c,i)=>[sync+216*(i+1),"Command "+c,"State "+registers.find(r=>r.i===i+1).state]),
        [sync+216*(ops.length+guard.length),"Classifier",guard],
        ...(padding?[[stop-21,"Cancelling pairs",padding+" × AA"]]:[]),
        [stop,"First pulse test",s.route.hits.length?"Accept":"Reject"]]);
  }
  if(s.intervals)return inspect("Follow the instruction times",
    "Each eight-cell clock word starts a NAND. A one comes back in eight ticks. A zero takes twice as long.",
    s.intervals.map(({t,u,v,stored,gap})=>[t,"NAND("+u+", "+v+")","Store "+stored+" · next +"+gap]));
  if(s.chain)return inspect("Three connected gates",
    "Each row starts with X, the value left by the previous controlled flip. The raw polarity can depend on the launch.",
    s.chain.map(({t,x,b,z,out,step})=>[t,"X B Z = "+x+b+z,"After "+step+" ticks → "+out]));
  if(s.mode==="timed")return '<h2>Five dates to try</h2><p>Keep ABC fixed and choose the round on the starting row.</p><div class="revisit-list">'+
    [[13,"NOT A"],[38,"A AND B"],[39,"NAND(A, B)"],[40,"A implies B"],[52,"A OR (B AND C)"]].map(([n,f])=>link("timed",n,s.state,27+8*n,"Round "+n,f)).join("")+"</div>";
  if(s.counts)return inspect("Read the blocks",
    "Each row here marks a change of count or the last block check. The reader starts at site 1 and skips each complete 0100110 block.",
    s.counts.filter((e,i)=>!i||e.delta||i===s.counts.length-1).map(e=>[e.t,"Count "+e.d,e.stop?"Report 01":"Next bit at "+e.x+" = "+e.p]));
  if(s.flow)return flowLesson(s);
  if(s.mode==="travelpair")return inspect("Trace the two registers",
    "Jump to each instruction. The pair on the right becomes the input of the next row.",
    s.history.map(({t,op,x,y,out})=>[t,op==="N"?"NAND":"Toggle",String(x)+y+" → "+out]));
  if(s.mode==="frontnor")return inspect("Follow the NOR result",
    "Read each pair and follow its answer into the following gate.",
    s.sequence.map(({t,x,b,next})=>[t,"NOR("+x+", "+b+")","Next = "+next]));
  if(s.mode==="quick")return `<h2>Two sharp bounds</h2><p>Choose one extreme. The same stationary detector watches both examples.</p><div class="revisit-list">${
    link("quick","4CB3F1163",0,128,"Longest wait","Transfer 17")+
    link("quick","4CB3F1163",0,132,"Capture B","Site 2")+
    link("quick","4CB3F1163",0,136,"Next value","Register")+
    link("quick","95AEBB",0,62,"Eight sums","111")+
    link("quick","95AEBB",0,70,"Ninth sum","Low")
  }</div>`;
  if(s.mode==="select"||s.mode==="recall"||s.mode==="reload"){
    const t=s.mode==="reload"?2900:s.mode==="recall"?300:20;
    return `<h2>Try all four input pairs</h2><p>Keep the gate${s.mode==="reload"?" and C":""} fixed. Compare the selected answer before the next step.</p>
      <div class="revisit-list">${["00","01","10","11"].map((ab,i)=>{
        const v=parseInt(s.word,16)>>(+ab[0]+2*ab[1])&1;
        return link(s.mode,s.word,s.mode==="reload"?2*i+(s.state&1):i,t,"AB = "+ab,GATES[parseInt(s.word,16)].name+" → "+v);
      }).join("")}</div>`;
  }
  if(s.mode==="storecmd"||s.mode==="tasks")return inspect("Follow each instruction",
    "Each row shows the register on entry. The last test is automatic unless an earlier one succeeds.",
    (s.log??s.writes).map(({t,c,k,q})=>[t,"Step "+(c??k),"Q = "+q]));
  if(s.mode==="schedule")return inspect("Your requested sequence",
    "Sites 5 to 17 start with "+s.input+". Choose a round to inspect the actual decision bit.",
    s.visits.map(({t,q},i)=>[t+6,"Round "+i,s.word[i]+" → "+q]));
  if(s.mode==="adder")return inspect("Read the arithmetic",
    "The first 63 rounds all give zero. The last nine sample times are listed below.",
    s.visits.slice(63).map(({t,q},i)=>[t+6,s.operation[i],q]));
  if(s.mode==="front")return inspect("Fresh destinations","The same gate answer appears 96 sites farther left at each visit.",
    s.arrivals.map(({t,p,bit})=>[t,"Site "+p,"Bit "+bit]));
  if(s.mode==="beacon")return inspect("Signal times","These are the first matches at the active station. Choose one to inspect its full pattern.",
    s.lamps.slice(0,8).map((t,i)=>[t,"Pulse "+(i+1),s.west?"West":"East"]));
  if(s.mode==="live")return inspect("Two reads per decision",
    "Choose a row to see the selected second site. The last digit is the next state.",
    s.decisions.map(({t,first,second,next})=>[t+155,first+" → "+second,"Q = "+next]));
  if(s.mode==="twin")return inspect("Follow the output","Each line gives the command CZ, the old G and the bit received at the next gate.",
    s.chain.map(({t,c,z,g,next})=>[t+84,"CZ = "+c+z,g+" → "+next]));
  if(s.stages)return inspect("What arrives at the next gate?","Each step consumes an old target D. Follow the running input X through each record BD.",
    s.stages.map(({t,x,b,d,next})=>[t+(s.mode==="mini"?28:330),"BD = "+b+d,"X "+x+" → "+next]));
  if(s.mode==="gate8"||s.mode==="chain8")return inspect("From one gate to the next",
    "A 000 pattern announces a zero one tick before it appears on both register cells.",
    s.events.slice(-4).map(e=>[e.tick,e.label,e.value]));
}
