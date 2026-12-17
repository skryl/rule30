# A physical branch for the eight-rule queue

The [eight-appendant compiler](../../double_relay_bobbin_track/overview/README.md) can start with a
branch before any compiled two-counter computation. A finite Rule 30 patch on
one fixed period-143 west and blank east computes this branch, emits the
selected bits, and raises a stationary alarm on the clearing branch.
[Lean verifies the connection](../../../Rule30/ForwardLoomB67ParityReach.lean).

* On odd parity of an arbitrary word `w`, the tag tape clears and the physical
  alarm rings. Every continuation bit comes out zero.
* On even parity, the tag tape reaches the **original** compiled two-counter
  tape at phase zero. The physical print sites give the selected continuation
  before expansion. The detector stays quiet forever in this case.

The exact theorem for arbitrary programs is
`tag halts ↔ physical alarm ∨ original two-counter program halts`.
An alarm for the resumed computation is still missing. The physical orbit
implements a compressed execution of the branch. It does not run a second
unbounded machine on the emitted word. Reading the print sites in order
takes an external observer. The alarm requires only a fixed local pattern.

## Try the closed example

For payload `1011` and continuation `0011111`, the resumed computation repeats
after entering a five-turn cycle. Here the alarm is **equivalent to
exhaustion**, for every finite input and every sufficient stride. The literal
cyclic tag replay and the AVX Rule 30 replay are independent.

```sh
python -m research forward_loom_b67_parity 1101
python -m research forward_loom_b67_parity 1100
python -m research forward_loom_b67_parity 1101 --flip 2
```

| Input | Actual prefix bits | Physical printout | First 0011 | Ordinary tag result |
| --- | --- | --- | --- | --- |
| 1101 | 01001 | 0000000 | tick 83,497 | empty after 146,048 commands |
| 1100 | 01000 | 0011111 | never | cycle of 1,872 commands |

The edit in the third run changes a single physical cell after the chosen
write. It reverses both the branch and the stationary alarm. The tag trace
shown by the script always describes the unedited source.

## How the tape selects a branch

Let `P` have length `2m` and a high at zero-based position `j ≥ m`.
Every compiled payload has a high at **exactly its midpoint** on the odd
junk lane. Write `H(0)=0` and `H(1)=P`. A turn consists of two ordinary
tag generations. At phase zero a turn keeps even positions. At phase four
it keeps odd positions and applies H. An odd old length toggles the phase.

1. Encode a zero in `w` by `2m` zeros and a one by a single one. Call the
   concatenation E. Use the same E twice, on either side of the center.
2. Let `n = |w|`, choose any `2^h ≥ 2mn + 3m` and set `D = 2^(h+2)`.
   A continuation zero becomes D zeros. For a one put a single one after
   `a = D/2 − mn − j` zeros, then `D − a − 2m` zeros. Call this center C.
   After H, each tile is exactly D bits wide.
3. Double each bit of C in place. Concatenate E, this doubled center, E
   again, then `2(2^h − 2mn)` zeros. Double every bit of that word and
   append one zero. Apply the standard X encoding for the initial tape.
   This construction never needs the parity or the outcome.
4. The first turn removes the outer doubling and enters phase four.
   During the second turn the first E generates `mn − m·parity(w)` bits.
   Each zero group writes m zeros. A singleton toggles the live half,
   alternating between no output and all of P. The second E compensates
   for the shift. Together they write exactly 2mn bits. Each inner pair
   contributes its substitution exactly once.
5. The resulting length is `D·|v| + D/4` for continuation v. The compiler's
   own next h+2 turns therefore select positions `D·i + D/2` and expand by H.
   A one tile contributes P[j] on even parity and a guard zero on odd parity.
   The displacement by m puts the sample past the end of P. For a compiled
   counter input, `Alphabet.restore` reconstructs the original tape from
   this selected word on the live branch.

[Channel](../../../Rule30/ForwardLoomB67ParityChannel.lean),
[Flow](../../../Rule30/ForwardLoomB67ParityFlow.lean),
[Lane](../../../Rule30/ForwardLoomB67ParityLane.lean),
[Fork](../../../Rule30/ForwardLoomB67ParityFork.lean) and
[Counter](../../../Rule30/ForwardLoomB67ParityCounter.lean) prove the construction.
[Phase](../../../Rule30/ForwardLoomB67ParityPhase.lean) identifies the exact ordinary
tag configuration at each prefix in the fourth generation.

## What Rule 30 does

The [panel](../../../Rule30/ForwardLoomB67ParityPanel.lean) uses the
[Dispatch installer](../../forward_loom_bobbin/dispatch/README.md) and stores the actual
eight appendants, concatenated, in the eastern header. The header is outside
the active control path. Neither the continuation nor the parity instructions
depend on a previous simulation. The board is independent of h.

Each parity bit d supplies one instruction `(0,0,d)`. At tick 32 of the
instruction a raw site carries `d XOR q`. At tick 33 this becomes the new
state, which indicates whether the corresponding tag scan enters the live
half. [Alarm](../../../Rule30/ForwardLoomB67ParityAlarm.lean) proves that flipping any
one of these writes reverses the detector.

For each continuation bit b, instruction `(b,0,b)` restores q at tick 33.
One tick later, a **single site** carries `b AND NOT q`. The
[copy proof](../../../Rule30/ForwardLoomB67ParityCopy.lean) extends the carrier's
fringe check through this site for arbitrary eastern material. Put
`J = Dispatch.start(n+|v|)`. For continuation index i and `k = n+i`,
[Print](../../../Rule30/ForwardLoomB67ParityPrint.lean) gives this bit at tick
`33k+34`, site `J+32−15k`. These are exactly the bits selected by the
ordinary tag reductions.

The listener tests `0011` at sites −2 through 1 on every tick, starting at
zero. Its first hit on clearing is `209·(33(n+|v|)+35)+315`. Site 2 misses
a clock high one tick earlier. On the other branch site 2 keeps its
period-11 trace forever. Neither rule time nor print positions have to be
known to recognize the hit.
