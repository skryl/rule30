# III. Memory and writes

[Reading guide](../README.md#reading-guide) · [Paper, p. 29](https://rule30.computer/rule30-computer.pdf#page=29) · [Interactive circuits](https://rule30.computer/#circuits)

## Choosing where to write

**[Use the value just written as an address](../research/watch_head/mux/README.md).**
Every 16 ticks a command toggles one of two bits. The new value
selects the next target. Later passes reproduce the original choices.

**[Interleave distant writes and whole-word tests](../research/quad/rhythm/README.md).**
Either instruction restores the starting layout for the next one.
A [timing comparison](../research/quad/delay/README.md) counts an extra 46 ticks for
each stored one. Any finite program can be prepared in advance.

**[Write a bit that selects the next destination](../research/watch_head/pipe/README.md).**
Every 512 ticks a circuit changes one bit in each of two pairs.
The bit just written in the first pair selects a target in the
second pair on the next sweep. A gate also controls the rate
of an unbounded carry scan.

Two other readers pass a computed command along a tape. A
[one-bit accumulator](../research/quad/courier/README.md) reads its own write
on the next tick. In a [two-bit stream](../research/transit/stream/README.md),
the last two writes select an operation on a fresh pair. Both
preserve the unread tape while moving away from earlier records.

**[Choose the destination with a NAND](../research/watch_head/route/README.md).**
[Run 11/01](https://rule30.computer/#circuits?demo=growth&mode=routed&t=2048).
The command 11 complements Y. Change it to 10 and the write goes to Z.
A second sweep reads the changed value and returns both records to
their starting values. The same command repeats every 4,096 ticks.

**[Change one record and read it back](../research/watch_head/choice/README.md).**
Two independent bits start in adjacent cells. Every 32 ticks the
controller changes one, preserves the other and stores a read in an
accumulator. The next read uses the changed value. The two addresses
[alternate forever](https://rule30.computer/#circuits?demo=growth&mode=twowrites&t=64).

**[Write into the next record](../research/quad/transfer/README.md).** A command
changes, then a copy of its new value controls a write across the
boundary. A NOR reads the result one tick later. In the
[first two pairs](https://rule30.computer/#circuits?demo=growth&mode=seam&t=595),
try changing the first triple from 010 to 000. The second write
moves from tick 970 to tick 985.

**[Send a decision through a tape](../research/quad/glider/README.md).** Two bits at
the end of the tape determine whether a pulse travels along it. In
390 ticks the pulse crosses one record and regenerates itself. Every
unread record continues its regular motion.
[Follow the first copy](https://rule30.computer/#circuits?demo=growth&mode=glider&t=393).
A [related bank](../research/quad/hidden/README.md)
uses the same storage principle to choose where to start a carry scan.

A [zero test on a field of any width](../research/watch_head/zero/README.md) toggles
a target if the field is blank and the enable bit is set. The output
enables the next operation. Every unread field survives. The initial row
specifies how many such operations the chain contains.

[Watch two banks interact](https://rule30.computer/#circuits?demo=storage&mode=banks&t=8192).
X0 became 1 at tick 4,096, so the second write goes to Y1. Click
**Flip one cell** to see what would have happened if X0 had been 0.
At tick 8,192 the same two Y cells hold `00` instead of `11`.

- [Watch a first write choose a target](https://rule30.computer/#circuits?demo=growth&mode=fresh&t=281).
  An expanding word reaches site −8 at tick 9. Restoring that bit to its
  background value reverses every later choice between two targets.
  [The proof](../research/general/fresh_storage/README.md) also connects new cells to recurring
  writes at unboundedly many locations on this same orbit.
- [Read a changing input again](https://rule30.computer/#circuits?demo=growth&mode=sensor&t=5228).
  Every 373 ticks the [controller](../research/general/sensor_orbit/README.md) reads seven current
  sites, branches and sends a gate output back. A stationary detector
  reports the positive samples. Try [Rescan](https://rule30.computer/#circuits?demo=growth&mode=sensor&state=0&t=379)
  to let the next read decide afresh.

- [Follow a stored pair](https://rule30.computer/#circuits?demo=growth&mode=retain&t=512).
  Address and data `010` at tick 338 return intact at tick 512.
  Choose **Flip one cell**. The next read becomes `000` and the second
  bank changes its destination at tick 620. The [retention proof](../research/general/retained/README.md)
  also covers replacing any combination of the three cells in a diagnostic copy.
- [Compute a gate enable](https://rule30.computer/#circuits?demo=growth&mode=fuse&t=291).
  The [first operation](../research/general/nand_fuse/README.md) determines whether the second one
  can toggle a stored target. The net target is `p XOR (q AND r)`.
  This holds for any finite array size. Feeding the answer to the active
  controller on a growing tape is still open.

## Writing and reading a result

**[Read a hidden bit again](../research/watch_head/overview/README.md).** A reader loads the
bit at offset 51. The inverter changes it and restores both visible
registers in 920 ticks. At tick 954 the same reader encounters the
modified bit. Every return takes another 920 ticks.

**[Let the bit choose a bank](../research/quick_library/study_return/README.md).** A 90-tick
loop uses a stored bit to choose an address. It combines the bit with
a program bit using NAND, then writes the answer to the next input
site. A [second circuit](../research/quick_library/overview/README.md) holds two independent
inputs for a programmed wait and runs any binary gate on them.

**[Bring two distant bits together](../research/watch_head/dispatch/README.md).** A gap
of arbitrary length separates the operands. After their arrival, a
selector uses the near bit to choose what to read. Fifteen ticks later
the record holds the NAND of the original operands. The selector runs
indefinitely. Later operands come from the evolving word.

**[A gate that reads back two writes](../research/general/ruler_return/README.md).** Pick any digit
on the unbounded clock. After any even number of visits, one stored bit
controls whether the other changes the next gate. In an independent
[bank construction](../research/general/bank/README.md), a pair is written five ticks into a visit.
At tick 32 it changes the result and the timing of the next visit. A
fixed orbit has arbitrarily many banks active at once. Their separation
grows extremely quickly.

**[All four-input Boolean functions](../research/general/lookup/README.md).** On a common 16-cell
layout, an observer can select any of 65,536 functions by choosing a
site and a time. Each answer returns every 16 ticks along a moving line.
Run `make lookup_fast` and `./lookup_fast replay auto` to replay the
first 551,896 ticks on all 16 inputs.

**[A computed branch](../research/general/addressing/README.md).** Two input cells control the
timing of a later read. The result also reaches a common sample point.
[A wider array](../research/general/crossing/README.md) and [a growing scan](../research/general/sweep/README.md) show how a
moving reader can encounter information written by an earlier one.

## Two programmable gates

**One gate can feed any other gate.** Choose G and H from all 16
instructions. Two fixed patterns report R = G(A,B) and then H(A,R)
or H(B,R). [Lean checks all 512 programs](../research/quick/composition/README.md),
including a one-cell test of whether the second gate uses the value
that reached it. Neither detector ever reports again.

[Try the half adder](https://rule30.computer/#circuits?demo=growth&mode=compose&t=60)
with both inputs set to 1. Gate 6 computes the sum by XOR. Gate 2
computes carry by testing A AND NOT sum. Both answers travel from
site 4 to site 2 on the same orbit.

| Tick | What to watch |
| ---: | --- |
| [60](https://rule30.computer/#circuits?demo=growth&mode=compose&t=60) | The first 15-cell pattern announces sum 0. |
| [64](https://rule30.computer/#circuits?demo=growth&mode=compose&t=64) | The sum arrives at site 2, where the second gate takes its operand. |
| [140](https://rule30.computer/#circuits?demo=growth&mode=compose&t=140) | The second pattern announces carry 1. |
| [Flip the sum](https://rule30.computer/#circuits?demo=growth&mode=compose&flip=1&t=92) | In a separate copy, change just site 2 after tick 64. Carry is now 0 and arrives at 92. |

This two-gate program has a preset
[clock cutoff](../research/quick/cutoff/README.md). In a separate
[two-register loop](https://rule30.computer/#circuits?demo=growth&mode=travelpair&t=3807)
the last two computed values feed a NAND gate indefinitely. That
[loop](../research/general/traveling_pair/README.md) uses only two bits of state. The central
challenge is to keep making data-dependent decisions with a growing
supply of writable memory and no preset deadline.

- [Two independent answers](https://rule30.computer/#circuits?demo=growth&mode=outputs&t=236)
  cover all [256 maps from two bits to two bits](../research/quick/study_return/README.md).
- [A traveling NOR chain](https://rule30.computer/#circuits?demo=growth&mode=frontnor&t=3893)
  starts from [NAND of two literal cells](../research/general/traveling_nor/README.md).
- [A second decoder](../research/watch/dual/README.md) takes two previously computed
  operands. [Two selectable banks](../research/watch/banks/README.md) retain a choice
  across arbitrarily many visits.
- [A moving target](../research/general/mini_contact/README.md) receives a new write after
  642 operations. [A selector](../research/general/switch_chain/README.md) can change every
  subsequent address.
- [A stationary controller](../research/quad/station/README.md) reads a site beyond its
  finite input. A [programmable detector](../research/quick/priority/README.md) can
  report on any chosen round.
- [Nine-bit coverage](../research/general/transitivity/README.md) and a [criterion for arbitrary
  register widths](../research/transit/walk/README.md) concern externally chosen read
  times. They leave autonomous control open.

## Stored results after a clear

One Rule 30 run can clear a register, recover a computed answer
from storage and use it in another write. The [Lean proof](../research/watch/load/README.md) covers all 16 gates, arbitrary
finite right words and the remaining commands on the same orbit.

[Run XOR followed by NAND](https://rule30.computer/#circuits?demo=growth&mode=reload&word=6&state=7&t=2394)
with `A = B = C = 1`. The only input is the initial row.

| Tick | What to watch |
| ---: | --- |
| [2,694](https://rule30.computer/#circuits?demo=growth&mode=reload&word=6&state=7&t=2694) | The register is zero. All four input choices now agree everywhere through site 32. Site 71 holds XOR(A,B), one of 16 simultaneous answers. |
| [2,900](https://rule30.computer/#circuits?demo=growth&mode=reload&word=6&state=7&t=2900) | After 206 ticks, the XOR answer is at site 2. Input C is at −5. |
| [3,000](https://rule30.computer/#circuits?demo=growth&mode=reload&word=6&state=7&t=3000) | The same register contains NAND(XOR(A,B), C) = 1. The detector first reports one tick later. |
| [Change B](https://rule30.computer/#circuits?demo=growth&mode=reload&word=6&state=5&t=3060) | With B = 0 the final bit is zero. Lean proves the detector stays silent forever. |

[Run two loads with an early exit](https://rule30.computer/#circuits?demo=growth&mode=tasks&t=6001).
A program can freely mix gate loads, NAND instructions, clears and tests.
The example reaches its second load. Changing the first input pair makes
it [exit after one load](https://rule30.computer/#circuits?demo=growth&mode=tasks&word=611%2F1%2F%3F%2F811%2F%3F&t=3001).
Each load still gets A and B from the prepared program. For universality
we need a way to let computed data decide which growing records to
use next, with no limit imposed by the initial program length.

## Distant controls and repeated reads

| New replay | What to watch |
| --- | --- |
| [A distant control](https://rule30.computer/#circuits?demo=growth&mode=ribbon&t=808) | A [Toffoli gate](../research/compass/ribbon/README.md) uses an input from site 750. Two saved bits return in time to use the result one tick later. |
| [A 54-tick instruction set](https://rule30.computer/#circuits?demo=growth&mode=mxprogram&t=101) | [Sample, emit and clear](../research/quick/mixer/README.md) operate on two copies of a bit. Try `SECESE/110`. |
| [A permanent alarm](https://rule30.computer/#circuits?demo=growth&mode=mxloop&t=246) | A register keeps the OR of its initial bit and the samples so far. After its first positive sample a five-cell alarm repeats every 108 ticks. |
| [Thirty first reports](https://rule30.computer/#circuits?demo=growth&mode=mxalarm&t=3233) | [Change a single input cell](../research/quick/arrival/README.md) to advance the first alarm by a chosen number of slots. |

---

Next · [IV. Timing and arithmetic](timing.md)
