# A counter test that supplies the next physical carry

The [pulse counter](TWENTY_THREE_METER.md) has two comparison
instructions. In 48 ordinary Rule 30 ticks either comparison converts
an arbitrarily large pulse count to a single carry bit and clears the
count. The next full adder consumes that bit. The operation repeats
indefinitely on one untouched Rule 30 orbit.

The comparisons are **destructive**. A program specifies every
instruction address and the time of each visit at initialization.
The count, comparison result, later sums and carries arise during
the run. A periodic program containing comparisons has bounded gaps
between resets, so this alone cannot supply unbounded memory through
repeated tests. A stationary halt detector and universality remain open.

A [separate countdown](TWENTY_THREE_SATURATE.md) now retains an
independent two-bit phase and one data bit while subtracting from
the pulse count. The generated zero contact changes the next write.

## Replay

```sh
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_program
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_program 10+ 10+ 10- Z 00+ P 01+
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_program --rounds 8
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_program --rounds 8 --trial 3
python -m unittest discover -s tests/python/bobbin -p 'test_bobbin_relay_rail_twenty_three_program.py'
```

The program listing uses the two input bits first. The last character
chooses what the counter does with the low bit of the full-adder total.
The high bit becomes the next carry. A subtraction requiring a negative
count is illegal.

| Instruction | Next count | Next carry | Ticks | Rays |
| --- | --- | --- | ---: | ---: |
| `ab+` | count + sum | high bit | 540 | 800 |
| `ab-` | count − sum | high bit | 540 | 800 |
| `ab.` | count | high bit | 540 | 800 |
| `Z` | 0 | count = 0 | 48 | 72 |
| `P` | 0 | count > 0 | 48 | 72 |

The default example ends at count 2 and carry 1. Subsequent rows
labelled `echo` read both registers on fresh records. The number
of echoes is arbitrary. The terminal material carries the two
registers forever.

## A recurrent control experiment

Start with carry c at site −9, count zero, and repeat `00+ Z`.
The digit deposits c pulses and clears the carry. The test writes
the complement of c as the new carry. At tick 588j + 549 the cell
at site −267 − 284j reports the bit entering round j. From initial
zero the first eight reports are `01010101`.

The diagnostic trial runs a **separate** copy in which that cell
is flipped immediately after sampling round 3. The reports become
`01011010`. Lean proves that changing this one cell on any round
inverts every subsequent report. In the actual loop none of these
edits is needed. This is a causal recurrence observed on a moving
schedule. The state of this particular loop is only one bit.

The replay uses a finite program with enough copies for the requested
observations. The infinite theorem uses one recurring stream, with
both input choices sharing the same ultimately periodic exterior.
The bound on its preperiod plus period is 16 + 2^2064. It establishes
existence and is too large to use as a direct replay prescription.

## How the switch works

The incoming count is a run of 12-tick pulses before the carry marker.
At zero the first trits are already from the marker. For positive
counts the first pulse is identical for every magnitude. The first
16 rays of each test produce a shared outgoing history followed by
one of two short codes. Four more 14-ray records turn those codes
back into the ordinary carry markers. Both cases reach the same
unread tape on the same tick.

| Test | Key, low bit first | Shared chronological history | Code at zero | Code when positive |
| --- | --- | --- | --- | --- |
| `Z` | `0xdc05` | `202001212001` | `2121201212` | `212120021212` |
| `P` | `0x9375` | `220012202021` | `22212002` | `222120121212` |

The encoder prepares later command words by reversing the common
boundary histories of earlier instructions. This operation depends
only on the program. No register, sum or comparison answer enters
the stock encoder. The same stock works for either initial carry.
Unlike the [literal operand layout](TWENTY_THREE_METER.md), the
mixed program can change later physical fields when a preceding
opcode changes.

Every finite script has zeros to the east and the same repeating
20-ray word `0xf8ba8` to the west. Up to four 56-ray idle passes
align this word to one spatial phase across all programs. For script
width W and cost T, the finite patch ends by ray
16 + W + 56 × ((W / 4) mod 5) + 20T. The compiler stops earlier
when the same periodic tail has already synchronized.

## Raw samples

The first instruction starts at tick t = 0 and ray n = 16. Add
each instruction's tick and ray increments from the table to reach
the next. Ray r at tick T occupies site T − r.

| Observation | Tick | Ray |
| --- | ---: | ---: |
| Pair, first bit | t + 12k + 6 | n − 1 |
| Pair, second bit | t + 12k + 9 | n − 1 |
| Sum | t + 12i + 351 | n + 507 |
| Test contact, positive for either polarity | t + 9 | n |
| Test output carry | t + 54 | n + 71 |

Scan k from zero. The pair is `11` until k reaches the current pulse
count i. At that first different pair the first bit is the carry.
This scan is external diagnostic decoding. Only the fixed comparison
contact is needed to see whether the count is positive. The orbit
continues through the next addition without any observer.

## Checked results

All modules have prefix
`Rule30.BobbinRelayRailTwentyThreeParallelField`.
The main namespace is `TwentyThree.ArrayBit.Parallel.Field.Machine`.

| Ending | Main results |
| --- | --- |
| `Offset` | `Field.afterStep` restores any prepared next instruction. |
| `Select`, `SelectPin`, `SelectSwitch` | `Field.Select.branch`, `contact`, `diagnostic` certify the physical decision and one-cell trial. |
| `Program`, `ProgramRun` | `Op.execute`, `position`, `digit`, `compare`, `site` cover any legal prefix. |
| `ProgramPeriod` | `periodic`, `recurring` prove common exteriors for a recurring stream reachable through one legal pass. |
| `Loop`, `LoopSwitch` | `Loop.report`, `periodic`, `flipped` prove the recurrence and diagnostic for every future round. |
| `Finite`, `Align` | `Finite.execute`, `commonStock`, `aligned`, `finish` certify the explicit finite patch and fixed phase. |
| `ProgramScan`, `Echo` | `Finite.scan`, `positive`, `low`, `echo` verify intermediate and terminal decoding. |
