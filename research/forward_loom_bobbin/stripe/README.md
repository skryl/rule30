# A fixed oscillator for an unbounded family of Bobbin inputs

The same western field and the same two detectors work at every input
length. Each raw input bit is one physical cell. Changing one bit of a
fixed-length input changes just that cell. No search or tag execution
is needed to install the row.

Watch for **three consecutive lows at site 0**. Equivalently, watch
for **01 at sites 0 and 1** one tick before the third low. Lean proves
that either detector eventually fires exactly on exhaustion of the
[Bobbin cyclic tag system](../fifo/README.md) under either
of these input conditions. Indices start at zero.

* Every 1 is at an index congruent to 3 modulo 5. This includes
  all-zero tapes and the empty tape. All these inputs exhaust.
* The length is congruent to 4 modulo 5 and every index congruent
  to 3 contains a zero. Every such input containing a 1 survives
  forever. The other four positions in each group are unrestricted.

The detector has no deadline. On the tape of 5m+3 zeros followed by
a 1, the first triple ends at **7,489 + 11,739m**. Move that last 1
one position earlier and leave the length unchanged. The oscillator
then keeps its thirteen-tick rhythm forever.

The physical circuit detects the phase of the first 1, using an
extra high if there is none. This is a regular test. The same row
also supports an unbounded **external reader** that is correct on
every binary tape, including mixed phases. The physical alarm can
precede the moving reader's first empty visit. For `0001` the alarm
triple ends at 7,489 while the empty visit occurs at 27,904.
This construction does not derive an alarm from a generated empty
queue.

## Installation

Start with the phase-11 [Canal field](../../watch_head_canal/overview/README.md), which
has spatial period 533. Write input bit j at

    143 + 746j + floor(j/5).

The underlying field is low at every one of these cells. Thus every
group gets the same five writes, with one extra spacing cell between
groups. For input length n put a fixed high in the fresh group at
index `5(floor(n/5)+1)+3`. It reports end of input when the whole
tape is zero.

At `B = 3731(floor(n/5)+2)` write a high, then n modulo 5 zeros,
then the literal 21-cell program `10000 00100 01000 0 00110` followed
by blank cells. The first high among the group boundaries 0, 3731,
7462 and so on identifies B. The next high identifies the start
of the program and gives the remainder. An external reader now knows
the length and where to read every bit. The program returns on its
moving rays every 256 ordinary ticks.

## What Rule 30 does

A 1 encounters a different phase of the same field depending on
its position in the group. For the first 1 at j = 5m+r the responding
station is 41 times the number of hops in the table. Every station
farther west stays quiet before the listed event.

| r | Hops to site 0 | Distance of bit east of station | Local result |
| ---: | ---: | ---: | --- |
| 0 | 91m + 3 | 20 | Permanent lock at tick 122 |
| 1 | 91m + 20 | 69 | Permanent lock at tick 282 |
| 2 | 91m + 39 | 36 | Permanent lock at tick 236 |
| 3 | 91m + 57 | 44 | Launch at tick 135 |
| 4 | 91m + 75 | 52 | Permanent lock at tick 285 |

The launch sends the sixteen-bit packet `0x0adb` west. Each hop
takes 129 ticks and regenerates it. The first pair 01 at the origin
therefore occurs at 7,488 + 11,739m. Site 0 is low the previous tick
and the next scheduled high fails, completing 000. On the four
locked branches the eastern suffix is irrelevant forever.
[Signal](../../../Rule30/ForwardLoomBobbinStripeSignal.lean) proves these
results for arbitrary data more than 320 sites east of the responding
station. The nearest 1 is selected by the dynamics. The encoder
writes all the bits identically, without finding this index.

On the first input family, every populated Bobbin command is at
phase 3. It appends one zero, so the first sweep produces no ones.
On the second family the FIFO of one positions starts at write
residue 4. Without a 3, every digit produces at least one digit,
none is 3 and the write residue stays 4.
[Promise](../../../Rule30/ForwardLoomBobbinStripePromise.lean) proves the
two conditions.

## Where it fails

The clock still gives a definite answer for mixed inputs. On
`000111110` it rings, but after four FIFO generations the queue
reaches (4, [0]) and survives forever. On `1001` the first high
permanently locks the clock, but the FIFO exhausts after five
generations. [Examples](../../../Rule30/ForwardLoomBobbinStripeExamples.lean)
proves both counterexamples.

[Reader](../../../Rule30/ForwardLoomBobbinStripeReader.lean) uses the same
physical initial row. It reconstructs the launch age and compares
moving bands of cells at calculated times, then verifies which
visits follow earlier legal visits. This work can grow without
bound. The [stationary theorem](../../../Rule30/ForwardLoomBobbinStripeTriple.lean)
needs only the three observed cells in time and the input conditions
above. Universal computation and a general physical halt signal
remain open.

## Reproduce

```sh
make orbit_fast
python -m research forward_loom_bobbin_stripe 0001 --dates 5
python -m research forward_loom_bobbin_stripe 0010 --through 20000
python -m research forward_loom_bobbin_stripe 000000001
python -m unittest discover -s tests -p test_forward_loom_bobbin_stripe.py
lake build Rule30.ForwardLoomBobbinStripeTriple
```

The runner checks the literal row, each station handoff or permanent
lock prefix, the moving program at every strobe in the replay and
the stationary detector at every tick through the displayed bound.
The optional dates come from source arithmetic. The unbounded claims
use the Lean proofs.
