# A stationary read with no false alarms

The processor at site 8 runs a NAND feedback loop. A separate patch
on its left selects one round to report on sites −7 through 9.
Both detectors stay silent until that round. Exactly one reports,
once, and the other stays silent forever.

The round can be arbitrarily late. The timing patch depends only on
the round number. Changing a data bit changes one cell on the right.
There are no writes after initialization.

## Five readings of the same data

Use `Rule30.Quick.Priority.Timed.program`, with input `job n l`.
The input is n zeros, a one, then the data list l. The first three
data bits a, b, c occupy sites 50, 92, 134. Missing bits default to
zero and any additional data bits are unrestricted.

| Round n | Only possible tick | Positive detector reports exactly for |
| ---: | ---: | --- |
| 13 | 131 | ¬a |
| 38 | 331 | a ∧ b |
| 39 | 339 | NAND(a,b) |
| 40 | 347 | ¬a ∨ b |
| 52 | 443 | a ∨ (b ∧ c) |

These are five independent initializations, all using the same two
detectors. The positive detector is `01000011011000111` and the negative
detector is `01000011011000110`, both in increasing site order.
`Timed.functions` and `Timed.nand_gate` use eventual firing. A false
NAND means that the positive detector never fires, even long after
the read. `Timed.changes` localizes each input edit.

For any n, `Timed.unique` gives the entire time trace. Its only possible
report is at tick 27 + 8n, and the answer is the running processor's
physical site 9 at that instant. `Timed.active` proves that every site
from −6 rightward follows the unrequested computation through that
tick. `Timed.alternatives` gives a positive choice of round in any
17 consecutive rounds and a negative choice in any nine, with the
same data. This varies the timing patch between runs.

## How the read works

The date selects a finite history for site −7. The ordinary period-four
wall there is followed until the chosen tick. The bit goes low on
that tick, then remains high forever. Site −6 is high at the chosen
instant. The pair `01` at sites −7, −6 therefore occurs exactly once.
A fixed extension of that pair reaches the data bit at site 9.

The patch uses the existing backward reconstruction in
[`Stream.lean`](../../../Rule30/Stream.lean) on a single fixed reference input.
The reconstruction never sees a data bit. At the join the reference
and every data input agree at site −6 until the read. After the read,
the constant one at −7 masks the right neighbor. The window starts at
−7 − 4(28 + 8n) and ends at 42(1 + length(l)). A period-two left tail
and a period-seven right tail suffice for every input.

Run `python3 -m research timed` for an independent integer simulation of all
40 cases in the table. Lean covers arbitrary continuations and all
future times.

## Selecting a processor from any number of candidates

The underlying array uses a different encoding, `Priority.code`.
It has the same period-seven pattern on both sides. Candidate k is
one raw flag at site 8 + 42k, starting at k = 0. Initially all other
sites use the pattern `0010011` starting at site zero. The first high
flag determines the surviving processor. With all flags low, no
candidate detector ever reports.

* `priority`, `starts`, and `quiet` select the first high flag at tick
  19. The detector for k checks a contiguous pattern on sites 1 through
  9 + 42k. Every other candidate detector is permanently quiet.
* `First.feedback`, `First.live`, and `First.reuse` establish the NAND
  update and recurrent physical transfers from tick 21 onward. Every
  17 rounds include a transfer. Every nine rounds include a miss.
* `First.bus` gives all five readings in the table on the selected
  detector in a single uninterrupted run. The inputs are the three
  raw flags after the winner. At tick 131 the next bit has reached
  four adjacent physical sites. The feedback bit holds NAND at 333,
  implication at 341, and the original a again at 349.
* `Priority.panel` is a second request mechanism. It uses single-cell
  deviations at sites −34 − 8n. The nearest request gives the first
  report at 27 + 8n. If there is no request the pair stays silent and
  the processor keeps running. For this version the theorem controls
  the first report. Use `Timed.program` for permanent exclusion of all
  later reports.

The timing patch sets the observation date in advance. This proves a
read of an evolving computation at any chosen round. A controller
that requests a read when an unbounded computation halts remains open.
