# A generated second chance breaks the clock

On **01**, phase zero first reads a zero at site 82. The next
instruction reads a one at tick 4 and appends **10**. At tick 204,
phase zero tries again. Its new head is the generated one at
site 280. At tick 1584 the stationary receiver accepts operand 125,
after 144 unsuccessful trials. **Site 3 breaks at tick 1616.**

Changing either the writer at tick 4 or the generated head at tick
204 keeps site 3 on its original rhythm forever. Each edit also
removes every marked parse at tick 204. These are two separate
diagnostics. No ordinary run uses interventions, a schedule or a
stopping instruction supplied from outside the row.

## Fifteen initial tapes

Run appendants **ε, 10** from phase zero. Mark a one at phase zero.
The same [site-3 oscillator](../free/README.md) works on every tape
through length three, including the empty tape. It repeats
`10101111100` until an extra high completes `11101`. At the same
tick, sites 0 through 4 read `11011`. Each event occurs exactly once
on a positive trajectory. Afterward every 45 samples of site 3
contain an eleven-tick disagreement.

| Input | First marked command tick | Head site | First successful sample tick | First break |
| --- | ---: | ---: | ---: | ---: |
| Empty, 0, 00, 000 | Exhaustion | — | Never | Never |
| 010 | Writes forever | — | Never | Never |
| 1 | 0 | 82 | 275 | 307 |
| 01 | 204 | 280 | 1584 | 1616 |
| 10 | 0 | 82 | 616 | 648 |
| 11 | 0 | 82 | 858 | 890 |
| 001 | 20 | 96 | 275 | 307 |
| 011 | 780 | 856 | 880 | 912 |
| 100 | 0 | 82 | 330 | 362 |
| 101 | 0 | 82 | 462 | 494 |
| 110, 111 | 0 | 82 | 275 | 307 |

On **010** the tape returns to 010 after every two commands. The
first command drops a zero. The second consumes a one and appends
10 after the remaining zero. This repeats with strictly increasing
physical dates, starting at 0, 4, 780 and 844. The oscillator
enters a permanent waiting set by tick 264. This proves infinitely
many missed marked commands and a silent receiver on the same orbit.
It leaves open how to keep the receiver sensitive to arbitrary
later generated marks.

## Which bits matter

* On **11** change site 82 at tick zero. This gives exactly **01**.
  The first marked command moves from tick zero to tick 204, and
  the first break moves from tick 890 to tick 1616.
* On **01** change site 79 at tick zero. This gives **00** and
  prevents the break. Changing site 83 at tick 4 or site 280 at
  tick 204 also prevents it, independently.
* On **001** change the marked original head at site 96 at tick 20.
  This removes every marked parse at that tick and prevents the break.
* On **011** changing initial site 76 gives **010**. Changing the
  marked site 856 at tick 780 is already too late. The entire row
  through site 4 remains unchanged up to the tick-912 break. This
  case demonstrates agreement of outcomes without establishing a
  signal from the late head.

## The two-bit tape encoding

The [moving Queue reader](../../../Rule30/CompassQueueFourClock.lean) uses
the same Fast clock with period two and a header at site 84.
It counts commands by removing complete radix-four zeros from
the low end of its current age. For k completed commands and tape
bits b₀,b₁,… in head-first order, the age is

~~~text
4^k (1 + Σᵢ (1+bᵢ) 4^i).
~~~

The first nonzero digit is 1 at exhaustion, 2 for a zero head and
3 for a one head. After that, digits 1 and 2 encode subsequent
bits. Removing the head adds (2−b₀) 4^k to the age. Appending a
word adds its digits at the free end. Each unit of age takes two
ordinary Rule 30 ticks. The code needs two binary digits per tape
cell, down from three in the [earlier encoding](../queue/README.md).

The proofs for this reader cover any raw program, every finite
tape and arbitrary command counts. Its observation bands can grow
and move. The stationary detector uses none of those observations.

## Installation and checks

Use the same western half-line as the free clock. Sites 1 through
85 carry the following word with low bits at low sites and zeros
to its right.

~~~python
0x386a8e1a5a8e | (bits(tape) << 48)
~~~

[The encoder](quick_stop_four.py) selects fixed masks by tape
length. Sites 49 and 66 reveal the length. The first two symbols
are literal at 82 and 79. The third is at 76 after an initial
zero, 70 after 10, and 74 after 11. All three addresses are the
actual moving taps at initialization. The finite strip and masks
were found by search. The encoding uses no outcome or timing table.

Import [QuickStopFourResult](../../../Rule30/QuickStopFourResult.lean).
The oscillator namespace is `Rule30.Quick.Stop.Free.Port.Loop`.

| Theorems | What they prove |
| --- | --- |
| `initial`, `literal`, `read`, `first`, `second`, `last` | Decode all 15 tapes and read the header and physical addresses |
| `generated`, `originals` | First miss, intervening write and second opportunities at the actual dates |
| `writer_reject`, `child_reject`, `direct_reject` | Permanent vetoes and rejection of all marked parses |
| `initial_edits`, `late_survives` | Exact alternatives and the causal limitation on 011 |
| `commands`, `productive`, `unbounded`, `liveVisit` | Every raw move, including unbounded productive writing |
| `loss`, `negative`, `correspondence`, `correct`, `single` | Complete local clock behavior and functional simulation |

~~~sh
make orbit_fast
python3 -m research quick_stop_four --edits
python3 -m unittest discover -s tests -p test_quick_stop_four.py
lake build Rule30.QuickStopFourResult
~~~

The replay checks 15 ordinary trajectories and seven diagnostics.
The infinite guarantees use the Lean proofs.
