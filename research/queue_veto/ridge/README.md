# Unbounded queue growth on the same orbit as a one-site race

The [one-site race](../race/README.md) works unchanged on an infinite
family of cyclic tag programs. Each nonhalting job now has a queue
that grows without bound. Its arbitrary finite program word enters the
queue, with a separate moving ray for every symbol. [Lean](../../../Rule30/QueueVetoRidgeResult.lean)
checks the stationary verdict, the physical readings on all live
commands and a causal intervention on any program bit.

The limitation is important. **The two initial program pins already
determine termination.** The later program word changes the computation
on surviving branches. It cannot affect the race. An arbitrary machine
whose eventual halt depends on later data remains out of reach.

## The common detector

The first word at site 17 wins. Accept on `00010001000` and reject
permanently on `00010001001`. The same thirteen-state observer reads
every tick starting at zero and makes no edits.

All programs start on tape `1`. For program bits a,b and any finite
binary string w, use the seven appendants below.

| Phase | Appendant |
|---:|---|
| 0 | ab |
| 1, 2 | `1` |
| 3 | 896 ones followed by the encoded w |
| 4, 5, 6 | `11` |

In the code, precede each bit of w by a one and finish with a single
zero. Then expand each symbol s to the pair (s, NOT s). The phase-3
appendant therefore contains exactly 896 more ones than zeros.

The first generated head appears at tick 16, site 51. Its value
selects the second, at tick 32 on site 66 or tick 64 on site 98.
The 00 job empties after three commands. The others reach phase 3
with one or two ones. All four ordinary verdicts and all twelve
single and double diagnostics retain the [original decision
times](../../../Rule30/QueueVetoRidgeAlarm.lean) across every width.

## Growth certificate

Charge a tape by its number of ones minus its number of zeros.
Use seven times its charge plus a phase correction chosen from
`[-24, -2, -1, 0, -6, -12, -18]`. This
[score](../../../Rule30/QueueVetoRidgeGrowth.lean) increases by at least one
on every live command and is at most seven times the queue length.
A surviving job has score at least seven after three commands.
Thus its length after n+3 commands is at least (n+7)/7. This
also applies to surviving edited pairs with the original program fixed.

## Which physical site carries each bit

[Install](../../../Rule30/QueueVetoRidgeWrite.lean) begins with Race's periodic
western tail and blank eastern tail. For rank k find the rightmost
difference between the initial row and the row after 2^k ticks,
compensating for eastward motion by 2^k sites. [Board](../../../Rule30/QueueVetoRidgeBoard.lean)
gives a finite search bound at every stage. Changing the initial cell
at this address preserves its address and every earlier rank. Each
subsequent rank lies strictly farther west.

Begin at rank 900. For each framed symbol s, before complement
expansion, place two copies of s in adjacent ranks. All of these
positions are strictly west of −844. Every pair of program pins and
every payload determines a [distinct row](../../../Rule30/QueueVetoRidgeParse.lean).
Through tick 861 every cell read by the stationary detector depends
only on the unchanged part of the board. Its decision is already
absorbing by then.

On a live job set d to one when both generated heads are high and
zero otherwise. The queue has 1+d symbols at command 3, giving
extent 4+d. For the jth raw payload bit, counted from zero,
the [selected rank](../../../Rule30/QueueVetoRidgeTape.lean) is

```text
900 + d + 2(2j+1).
```

If its initial address is r, its moving site on tick t is r+t.
The bit is present there at three stages.

* Initially the rank holds the programmed bit.
* At tick 7 × 2^E the same bit supplies the actual phase-3 write
  mask, where E = 902+d+4|w|.
* At least 2^E ticks later, when the appended symbol becomes the
  queue head, the [physical read](../../../Rule30/QueueVetoRidgeRead.lean)
  returns that bit.

On a [diagnostic copy](../../../Rule30/QueueVetoRidgeTest.lean), flipping
that one site after the write-side sample reverses the later
physical reading at the original appointment. Every lower-numbered
rank remains unchanged forever. The ordinary run uses no flip.

The [compact reader](../../../Rule30/QueueVetoRidgeClock.lean) still carries
the external extent, command index and dates. Its readings identify
the logical queue on the orbit. The stationary detector receives
none of that information.

## Verification

```sh
lake build Rule30.QueueVetoRidgeResult
PYTHONPATH=. python3 tests/python/queue_veto/test_queue_veto_ridge.py
python3 -m research queue_veto_ridge 101
```

The replay uses the native runner for the exact common decision cone
and a separate source simulation through the complete first payload.
Constructing the rank-900 patch and evolving through the later physical
reads would be infeasible numerically. The unbounded claims use the
Lean proofs.
