# V. Growing storage

[Reading guide](../README.md#reading-guide) · [Paper, p. 75](https://rule30.computer/rule30-computer.pdf#page=75) · [Interactive circuits](https://rule30.computer/#circuits)

## Can a record be released and reused?

A [first-free scan](../research/watch_head/slots/README.md) chooses an address and
waits a time that doubles with each additional occupied slot.
A [second version](../research/watch_head/refund/README.md) frees lower slots and
reads the release on its next scan. Every positive slot gets reused.
A [growing word](../research/general/tide/README.md) can repeatedly lose one or two cells
without any fixed limit on its eventual width.

| Memory experiment | What returns |
| --- | --- |
| [Growing registers](../research/forward/register/README.md) and [three-tick writes](../research/forward/quarter/README.md) | On nonzero finite patches between blank tails, an answer can become a later operand on the same ray. |
| [A new address](../research/forward/mux/README.md) and [guarded transfers](../research/forward/lanes/README.md) | A fresh write selects a member of another pair. Distant stations can communicate more than once. |
| [Paired archive](../research/quad/amp/README.md) and [two-write command](../research/quad/duplex/README.md) | A growing number of stations can repeat two writes together. A truth table can combine the two results. |
| [Timing choice](../research/quad/wave/README.md) and [retention](../research/quick_library/seal/README.md) | A bit chooses both an address and a delay. Another switch determines whether a change survives a return. |
| [Distant read](../research/quick_library/courier/README.md) and [two writes](../research/quick_library/rank/README.md) | A command toggles, reads and restores one of two records. Elsewhere their NOR gates access to growing memory. |

## Adding digits and preserving old results

**[How far away can an operand start?](../research/general/port_write/README.md)**
A single gate runs every 14 ticks. Its answer becomes the next
first operand. Change the input at site 257 and the first different
answer appears [at tick 1,330](https://rule30.computer/#circuits?demo=growth&mode=threegate&t=1330).
Lean verifies this pair. A separate [replay at site 16,385](https://rule30.computer/#circuits?demo=growth&mode=threegate&word=101/16384&t=104076)
gives a later difference. An external decoder can recover earlier
data from the growing record. General internal access is open.

**[One reader for all depths](../research/quick_library/braid/README.md).**
This reader revisits every finite prefix of the prepared tape and
uses bits that it has just changed. A related [gate sequence](../research/quick_library/chain/README.md)
uses a physical decision to choose a short or long step. The schedule
of addresses still comes from the program at launch.

**[Rewrite the old records on a growing bank](../research/forward/wall/README.md).**
Start with one 1 on a blank line. Every sweep adds a new controller.
All older controllers write again and use the changed values. A hand
alternates between two records. Each controller can use its own result
to select a second write. Passing a command between controllers remains open.

**[Let a write choose the next destination](../research/forward/storage/README.md).**
The value written in one pair determines which cell to toggle in the
next pair. Every new sweep displays all the old writes in reverse
order, two ticks apart. Those archived values return unchanged.

**[Count up or down](https://rule30.computer/#circuits?demo=growth&mode=duplex&t=930).**
Start at −3 and count up. At tick 930 sites −7 through 3 signal
zero. Start at 3 and count down to see exactly the same signal.
The [proof for either direction](../research/compass/duplex/README.md) covers all
signed initial values.

**[Let the count reverse itself](../research/compass/switch/README.md).** A different
counter computes a new direction every 64 ticks. At tick 50 the parity
of the count has changed a memory bit if the count is odd. That bit
controls the reversal 14 ticks later. Every four steps include two
reversals. A single 18-cell word reports both visits to zero.

**[Let an earlier write choose the next gate](../research/forward/chain/README.md).**
Each four-bit record offers two operations. A one from the previous
record chooses NAND of the first pair. A zero chooses OR of the second.
The new answer controls the next record. Each sweep revisits the old
records and adds one. After the last programmed record the remaining
ones simply invert the incoming decision.

**[Watch a carry return](https://rule30.computer/#circuits?demo=growth&mode=carryscan&t=11).**
Start from one live cell. Digit 3 is written at tick 11. Follow its
moving path. The bit changes again at tick 12, then returns to the
written value for the next read at tick 16. The [carry proof](../research/watch_head/contact/README.md)
handles all digits and visits. Each scan increments the count.

**[Test the starting count](https://rule30.computer/#circuits?demo=growth&mode=walltest&t=6).**
A [growing register](../research/compass/four_counter/README.md) starts in state X = 1.
Try Y = 0, 4, 8 and 16. A [fixed observer](../research/compass/four_alarm/README.md)
reports positive inputs at ticks 2, 6 and 9 respectively. The zero
input stays silent forever, even as the count increases.

**[Watch for one exact word](../research/compass/four_signed/README.md).** A signed
version accepts any integer Y. On input (3, −4) the moving controller
reaches state (3, 0) at tick 8,192. The nine fixed sites 0 through 8
then read `111001010` for the only time. The trajectory is predictable
from the initial rank.

**[Read a signed count in series](../research/compass/four_serial/README.md).** One
column gives the low digits of the count to any precision. A changed
bit physically selects a gate two addresses deeper. The schedule
still implements counting.

**[A growing clock and a transducer](../research/general/arithmetic/README.md).** An initial gate
selects the phase of an unbounded sequence of clock doublings. A separate
two-cell representation turns a physical observation into a question
about repeated passes of a three-state transducer.

- [Watch a word grow](https://rule30.computer/#circuits?demo=growth&mode=grow&t=41).
  Enter `1023`. After padding, the word has 7 digits. Every pass rewrites
  all digits and supplies 4 more. After 7 passes the entire physical row
  is a fresh encoding of the 35-digit result, shifted 7 sites right.
  [The proof](../research/general/growing_word/README.md) works for every finite input and every pass.
- [Read beyond the end marker](https://rule30.computer/#circuits?demo=growth&mode=append&t=7958).
  A finite program ends. [New records](../research/general/append/README.md) keep arriving forever.
  At a checkpoint [every old low bit](../research/general/reread/README.md) feeds its own later gates.
  What gets added is still restricted to alternating zeros and padding.

## Two growing words and their stop tests

A [moving reader](../research/quick_library/steer_word/README.md) checks seven bits,
rewrites the entire growing word and steps one site to the right.
When the test succeeds, the reader turns back. Changing just one
cell 113 positions into the data can change the nineteenth decision
from a return to permanent escape.

A [reset experiment](../research/motor/loop/README.md) supplies a 62-bit frame
after the reader. A NAND result helps write a bit that decides
whether the frame returns again. [Inspect tick 44](https://rule30.computer/#circuits?demo=growth&mode=writeback&word=10&t=44).
With [three literal inputs](../research/motor/triple/README.md) all eight cases
reset three times. A gate flips the third input exactly when the
first two are zero. In one case its output affects the fourth reset.

In a different layout, every four ticks Rule 30 rewrites a hexadecimal word
and checks its first digit. The first `01` at two stationary cells
is the machine’s report. The word can keep growing forever.
The [Lean proof](../research/general/watched/README.md) covers every input and every live pass.
Yet [every first report is before 4 × 123⁸⁷ ticks](../research/watch/deadline/README.md),
even if the entire right half is free. This gives a decision procedure
for this stop test and rules out using it to detect universal halting.

## One bit decides whether the machine stops

| Start | Follow the bit | Outcome |
| --- | --- | --- |
| [`88AA2`](https://rule30.computer/#circuits?demo=growth&mode=watch&word=88AA2&t=0) | [Site 33 at tick 20](https://rule30.computer/#circuits?demo=growth&mode=watch&word=88AA2&t=20) | [First report at tick 108](https://rule30.computer/#circuits?demo=growth&mode=watch&word=88AA2&t=108) |
| [`882A2`](https://rule30.computer/#circuits?demo=growth&mode=watch&word=882A2&t=0) | [Site 13 at tick 56](https://rule30.computer/#circuits?demo=growth&mode=watch&word=882A2&t=56) | [Permanent silence proved at tick 72](https://rule30.computer/#circuits?demo=growth&mode=watch&word=882A2&t=72) |

The two initial rows differ only at site 13. At tick 20 they differ
only at site 33, twelve cells beyond the end of the initial input.
The difference returns to site 13. Both runs use ordinary Rule 30.
[Lean checks the entire rows](../Rule30/WatchedSwitch.lean).
The new [score test](https://rule30.computer/#circuits?demo=growth&mode=watch&word=882A2&t=68)
already certifies silence at tick 68, four ticks before the run enters
the older silent set.

An extra seven cells also change a long delay into permanent silence.
With the same payload after [12 blocks](https://rule30.computer/#circuits?demo=growth&mode=watch&word=7A55B613D8377713B264C993264C993264C99&t=580)
the first hit is at tick 580. After [13 blocks](https://rule30.computer/#circuits?demo=growth&mode=watch&word=3D2ADB09EC1BBB89D93264C993264C993264C99&t=604)
the score stops decreasing at tick 604.

For a longer example, [follow `71A09`](https://rule30.computer/#circuits?demo=growth&mode=watch&t=240).
Two identical 15-byte runs precede the first report at tick 240.
Change [one fresh cell](https://rule30.computer/#circuits?demo=growth&mode=watch&flip=1&t=140)
at tick 28 in a separate comparison. The low bytes agree through tick
120, then diverge. The changed run stays silent forever.

## A seven-cell counter

**A counter can grow, shrink and report at zero.** At site 1, count
complete copies of `0100110`. Every four ticks the cells that follow
these blocks decide whether to add up to three units or consume one.
Attempting to subtract from zero gives the first `01` at sites 0 and 1.
[Lean verifies the counter](../research/watch/unary/README.md) for every finite input word.

| Try it in the simulator | What happens |
| --- | --- |
| [Start at 3](https://rule30.computer/#circuits?demo=growth&mode=unary&t=28) | Three increases and six decreases bring the count to zero at tick 268. The detector reports at 308. |
| [Start at 4](https://rule30.computer/#circuits?demo=growth&mode=unary&word=4&t=336) | One extra block changes the outcome. The proof guarantees silence forever. |
| [Program +1 or −1](https://rule30.computer/#circuits?demo=growth&mode=policy&t=125) | One gate chooses the sign. Another produces a repeating bit. All 256 pairs work for a single programmed update. |
| [Use the count in NAND](https://rule30.computer/#circuits?demo=growth&mode=handoff&t=205) | From one block, the new count is zero or two. On a missed test the accumulator receives that distinction and uses it in the next write. |
| [Flip one alarm bit](https://rule30.computer/#circuits?demo=growth&mode=counterflip&flip=1&t=157) | A separate copy reports at tick 205. The original stays silent with the same count. |

**Three more steps toward autonomous control** work in separate
constructions.

- [Two records return](https://rule30.computer/#circuits?demo=growth&mode=remote&t=3299)
  to site 1 for [XNOR](../research/quad/remote/README.md) after ten quiet reads. Change
  either stored bit at tick 544 on input 00 to reverse the result.
- [A NAND sets its own clock](https://rule30.computer/#circuits?demo=growth&mode=pace&t=21).
  The [next instruction](../research/quick/dispatch/README.md) starts in 8 ticks after a
  one or 16 after a zero. This continues indefinitely.
- [A controlled flip](https://rule30.computer/#circuits?demo=growth&mode=dyadic&t=1292)
  hands its result to the [next gate](../research/general/dyadic_chain/README.md) at the same
  cell and tick. This chain has no last stage. Its gate times grow
  by a factor of four, and the launch time chooses the operands.

## Stationary readers and gates

**[Use a computed address every 33 ticks](../research/quick_library/pulse/README.md).**
Three repeating commands compute a selector, check the selected
response and let the result affect the next write. A fixed twelve-cell
pattern signals the selected answer, with no hits between instructions.

**One scanner keeps coming back.** Every 2,634 ticks the same three
cells feed a gate. Its result sets a counter. A second gate restores
the count to one, then the scanner reads the changed word again.
On [input zero](https://rule30.computer/#circuits?demo=growth&mode=scanraw&t=3587)
the first two results are both one. [Flip only the first result](https://rule30.computer/#circuits?demo=growth&mode=scanraw&flip=1&t=3587).
The next operands change from `010` to `101` and the next result is zero.

**[Pick any twelve output bits](https://rule30.computer/#circuits?demo=growth&mode=scanner&t=29927).**
The [accelerated search](../research/general/scanner_search/README.md) found all 4,096 sequences by
varying just eighteen sites of the initial row. An independent simulation
replayed all 49,152 outputs. A [separate Lean run](../research/general/scanner_search/README.md#what-lean-checks)
verified all 4,096 witnesses and the detector timing for all twelve passes.
The table supplies a starting word. The
simulator runs Rule 30 to compute every reading.

| Input | Readings | Detector |
| ---: | --- | --- |
| [1,859](https://rule30.computer/#circuits?demo=growth&mode=scanner&t=29927) | `010101010101` | Alternates for twelve visits |
| [19,449](https://rule30.computer/#circuits?demo=growth&mode=scanner&word=000000000001&t=29927) | `000000000001` | First report at tick 29,927 |
| [68,012](https://rule30.computer/#circuits?demo=growth&mode=scanner&word=000000000000&t=31608) | `000000000000` | Silent through tick 31,607 |

Lean proves the [return and measurement law](../research/compass/scanner/README.md) for
**every** pass and the [last two detector results](../Rule30/CompassExamples.lean)
for **every** tick in the displayed interval. Choosing twelve outputs
in advance is a finite capability. We still need an unbounded way to
select and reuse earlier results as the program runs.

**[Two gates share one physical cell](https://rule30.computer/#circuits?demo=growth&mode=gatepair&t=11489).**
Choose any of the 16 instructions for G and any for F. The new
[compiler](../research/general/scanner_chain/README.md) handles all **256 pairs**. It chooses
an initial word and independent encodings of A, B and C from the
two gate names. The first answer X = G(A,B) is the actual bit that
the second gate uses to compute F(X,C).

Try two NANDs with all inputs one. The five commands are `11S1S`.
The S command reads the changing word.

| Tick | Site 296 | Ordinary | [Change just X](https://rule30.computer/#circuits?demo=growth&mode=gatepair&flip=1&t=11489) |
| ---: | --- | ---: | ---: |
| 953 | Write A | 1 | 1 |
| 3,587 | Write B | 1 | 1 |
| 6,221 | [Compute X](https://rule30.computer/#circuits?demo=growth&mode=gatepair&t=6221) | 0 | 0 → 1 |
| 8,855 | Write C | 1 | 1 |
| 11,489 | Compute NAND(X,C) | 1 | 0 |

Lean proves the [two-gate theorem](../Rule30/CompassCompiler.lean),
including the effect of forcing X to either value. An independent
replay matched all 6,144 ordinary and comparison runs. A single
detector can ignore all earlier writes and report just a final one.
[Try all four commands](https://rule30.computer/#circuits?demo=growth&mode=write&t=8855)
or [build one gate](https://rule30.computer/#circuits?demo=growth&mode=writegate&t=6221).

**Universality remains open.** This compiler handles two dependent
gates. Keeping the controller running is possible, but its data word
changes. We have no general rule for passing the resulting word to
the next computation while preserving access to growing memory.

Other recent results include [eight cyclic instructions](../research/quad/command/README.md),
[a stored answer recovered after reset](../research/quad/command_recall/README.md),
[a loop where a bit changes gate timing](../research/quick/twenty/README.md), and
[a repeating program with a moving reader](../research/watch/relay_cycle/README.md).

## What comes back after a reset

**[Four answers come back after resets](https://rule30.computer/#circuits?demo=growth&mode=cascade&t=78336).**
Start with `11`. A gate writes an answer, its flag resets, and a later
instruction recovers the answer from the evolving row. It then feeds
another gate. Select **Write**, **Read** or **Gate** to inspect each
transfer. The rightmost occupied site was 62 at initialization.
All four records lie in space that started blank.

| Write site | Tick stored | Tick read at site 7 | Next gate at site 1 |
| ---: | ---: | ---: | ---: |
| 1,625 | 7,616 | 15,776 | 20,136 |
| 2,169 | 22,304 | 33,728 | 37,816 |
| 2,441 | 40,256 | 51,408 | 57,400 |
| 2,985 | 60,384 | 75,072 | 78,072 |

[Clear only the first record](https://rule30.computer/#circuits?demo=growth&mode=cascade&flip=1&t=78336)
in a diagnostic copy. The reads change from `0101` to `1010` and the
report at 78,336 disappears. The [proof](../research/quad/command_relay/README.md)
establishes four transfers in the first cycle for all four ordinary
inputs. The controller repeats forever. Carrying out this sequence of
transfers for an unbounded number of cycles remains open.

## Repeated decisions and deep reads

The [two shuttle branches](../research/quad/shuttle_join/README.md) return the selected
value to site 29 at tick 3,037. A [368-tick selector](../research/quad/funnel/README.md)
uses its last answer to choose the next source. Its older records
remain externally decodable.

**[A stored decision selects a transfer](https://rule30.computer/rule30-computer.pdf#page=102).**
A [2,270-tick loop](../research/quad/shuttle/README.md) stores a bit, resets every cell
to its left, reloads the bit and uses it to control a NOR. The answer
becomes the next stored bit. These steps repeat indefinitely. On the
first choice, the circuit takes the complement of A or B according
to the NOR of two other inputs. We still need to identify the later
operands as logical records chosen by the computation.
[Follow the record home](https://rule30.computer/#circuits?demo=growth&mode=shuttle&t=1459).
The input `0010` selects B. Flip the record in a diagnostic copy to
see A take its place.

**[A reader reaches past the visible registers](https://rule30.computer/rule30-computer.pdf#page=103).**
After one write and after three writes, the first 156 cells agree.
The [same reader](../research/watch/ray/README.md) can tell the two histories apart.
One run first reports at tick 60,083. The other stays silent forever.
For any depth we can find and distinguish two histories that agree
that far. We prepare the reader for the pair before the run. Getting
the running machine to choose where to read remains open.
[Compare the two visits](https://rule30.computer/#circuits?demo=growth&mode=rayread&t=871).
Change **Visit** from 1 to 3 to see the corresponding read at tick
2,367. The two cells change from `00` to `01`.

## Read the value that was skipped

Start with a pair, an address and a
[fixed station](../research/quick_library/pulse_deck/README.md). At tick 11 it has
chosen one bit of the pair. At tick 208 its register has cleared.
[Look at site 12 at tick 220](https://rule30.computer/#circuits?demo=growth&mode=deck&t=220).
It now contains the other bit. Two identical probes recover the
skipped value and then use it to gate the original selection.

The result chooses between two distant bits on a tape prepared at
the start. Try [three high tests](https://rule30.computer/#circuits?demo=growth&mode=deck&t=832)
and then [one low test](https://rule30.computer/#circuits?demo=growth&mode=deck&word=10/101/01&t=832).
The final report disappears. A separate [repeating probe](../research/quick_library/pulse_loop/README.md)
uses the same command every 52 ticks.

## Three bits that keep returning

A [growing bank](../research/forward/balance/README.md) loads three physical bits
at each station. One bit selects the direction of a two-bit count
or enables a toggle, depending on the spacing. The three final bits
return at the next load. The [earlier carry circuit](../research/forward/carry/README.md)
passes a decision to a higher level. A way to change each station's
program during the run is still missing.

---

Next · [VI. Scans and transformations](scans.md)
