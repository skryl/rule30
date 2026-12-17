# A literal eight-rule input digit reaches a running stationary latch

A single Rule 30 row now carries an eight-rule computation and a physical
alarm whose answer agrees with it on an infinite family of inputs.
The only difference between paired inputs is site 4,033. A common
transport and a live [Octet](../octet/README.md) gate process that
site. The detector checks a fixed word in the column at −884.

**The alphabet and input family matter.** The table has payload
`01001`. The terminal outcome on these inputs is determined by one
literal input digit. The stationary machine samples once, early, and
then stores the result. Even though the simulated time to the terminal
cycle is unbounded, this construction predicts it from that digit.
Receiving a command produced at an unknown late time remains open.
Rule 30 universality remains open.

## Why the answer is exact

Use the nonerasing [eight-rule Latch](../../double_relay_bobbin_track/latch/README.md).
Its terminal event is entry into a singleton sweep, equivalent to the
three high commands ten steps apart. The cyclic tag system keeps running
on a fixed terminal cycle afterward.

Define n₀ = 19 and nₕ₊₁ = 4nₕ − 23. For m ≥ 0, set N = n₃ₘ₊₇.
The word is `10b` followed by N − 3 zeros. The smallest N is 185,693.

* The [sweep proof](../../../Rule30/TrackChimeVaneLength.lean) takes every fourth
  digit starting at index two. The only possible high is b. Every two
  sweeps on a high reduce nₕ₊₁ to nₕ and produce `001001` followed by
  zeros. The same digit is again selected.
* A low produces all zeros and reaches a singleton. A high gets back to
  length 19 and enters an alternating pair of length-10 words.
  [Lean proves](../../../Rule30/TrackChimeVaneLive.lean) that no intermediate
  sweep on the high branch has length one. Any singleton at sweep i
  requires 2ⁱ ≥ N.
* On the raw eight-rule program a high at command 16, counting from
  zero, already identifies the terminal branch. Any triple beginning
  at command j requires j + 10 ≥ 8N. The
  [comparison](../../../Rule30/TrackChimeVaneLink.lean) proves equality of the
  stationary answer and the [external reader](../cycle/README.md)
  on the same row. That reader still determines its own dates and sites.

## Physical route

Sites below zero contain one fixed ultimately periodic control.
Sites 0 through 28 hold label 5. The common eastern strip overlaps the
first six cells of the literal [Uniform](../../track/uniform/README.md) encoding
beginning at 4,023. Five padding zeros give the exact shared prefix.
The [installation proof](../../../Rule30/TrackChimeVaneBoard.lean) checks every
site of the two rows. There is no second copy of b.

| Tick | Site | Physical observation |
| ---: | ---: | --- |
| 0 | 4,029 | `0110b`, ending at the third literal input digit |
| 482 | 3,869 | Holly label 10 on b = 0, label 4 on b = 1 |
| 482 + 16k | 3,869 − 7k | The label advanced by k modulo 16 for 0 ≤ k ≤ 146 |
| 2,818 | 2,847 | Final spin, label 12 or 6 |
| 13,732 | 276 | `01101` or `01010`, with the standard Octet request enabled |
| 14,562 | 0 | Output label 3 or 13 |
| 1,048,576 | 0 | First stored answer, in the other clock half |
| 2,113,823 | −884 | First alarm starts exactly on b = 0 |

The [spin proof](../../../Rule30/TrackChimeVaneSpins.lean) covers every
intermediate label. A [direct packed light cone](../../../Rule30/TrackChimeVaneSeed.lean)
checks the remaining interaction with the running gate.
[Contact](../../../Rule30/TrackChimeVaneContact.lean) only needs the usual
stationary issue and the input through site 14,012. It allows every
higher continuation.

The [return control](../../../Rule30/TrackChimeVanePlate.lean) routes the initial
gate answer to a quiet or loud terminal state. Both states bypass
further requests and change clock half on every return.
[Clock.alarm](../../../Rule30/TrackChimeVaneClock.lean) covers every ordinary
tick. With b = 0 matches start at 2,113,823 + 2,097,152k for k ≥ 0.
With b = 1 no match ever starts, regardless of the remote continuation.

## Reproduction

```sh
lake build Rule30.TrackChimeVaneLink
make orbit_fast preload_fast
python -m research track_chime_vane
python -m unittest discover -s tests -p test_track_chime_vane.py
python -m research track_chime_vane --full
```

The quick replay checks the physical packet, 147 Holly labels, contact
and return on each branch. The optional full replay adds two complete
subslots and samples 379 bits of the fixed detector at each of three
candidate starts. The all-time claim follows from Lean.
