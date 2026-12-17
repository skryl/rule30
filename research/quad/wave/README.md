# A written selector chooses a carry location and a memory clock

In one Rule 30 orbit, a newly written bit chooses **which of two
independent cells changes** and **whether a register carry reaches
the second cell after 2,048 or 4,096 ticks**. A receiver uses the
selected cell's new value 22 ticks after the change. Both data cells
are reused. The original pair returns intact alongside a selected
readout, then the entire local operation repeats.

The same orbit contains a binary register of unbounded precision.
Every sufficiently deep carry location also runs a recurring pair
of addressed writes. Any finite list of independent inputs can be
encoded at distinct locations by a finite initial patch between the
same two periodic backgrounds.

The leading selector repeats with a fixed value at its 4,096-tick
appointments. Each fixed finite strip has a finite period in the
moving frame. The binary count keeps advancing. We still need a
way to let the growing state control a succession of new operations
on unbounded memory. There is no universality or halting theorem here.

## Follow the first two writes

At tick t, ray j means ordinary site j+t. The first seven rays in
descending order from −1 are named C, B, A, Z, D, E, F. At time zero
the first four are 1, 1, NOT a, 1. At tick 68 the seven hold
0, 1, a, 1, d, e, f. All four parameters a, d, e, f are arbitrary
independent bits. The initial D, E and F depend on these parameters.

```sh
python3 -m research quad_wave --selector 1 --data 010
python3 -m research quad_wave --selector 0 --data 010
python3 -m research quad_wave --selector 1 --data 010 --flip selector
python3 -m research quad_wave --selector 1 --data 010 --flip undo
```

The last two commands are **diagnostics**. Each changes just one
ordinary cell at one time. The selector diagnostic changes site 65
at tick 68. It reverses the choice between D and E on every future
call and changes the spacing of carries at E. The undo diagnostic
restores the chosen member at tick 2,116 and reverses the literal
answer at site 2,131 at tick 2,138.

| Ordinary input | Tick 68, DE | Tick 2,116, DE | Tick 2,138, F | Tick 4,164, DE | Tick 6,212, DE | Tick 6,234, F |
| --- | --- | --- | --- | --- | --- | --- |
| a = 1, DEF = 010 | 01 | 11 | 1 | 00 | 10 | 0 |
| a = 0, DEF = 010 | 01 | 00 | 1 | 01 | 00 | 1 |

Every 4,096 ticks starting at tick 68 the four control cells hold
0, 1, a, 1. Take d, e, f from the three data cells at that visit.
Here + means XOR on bits.

| Offset | Observation |
| ---: | --- |
| 2,048 | D′ = d + a, E′ = e + NOT a, F′ = f + (NOT a AND NOT d) |
| 2,070 | F = F′ + (if a then D′ else E′) |
| 2,284 | E = E′ + D′, F = F′ + NOT D′ |
| 4,096 | D = d, E = e + a, F = f + (a AND NOT d) |

Every second call starts with the original three data bits. At offset
7,940 of an 8,192-tick cycle all seven cells agree with their starting
values except that F receives the original selected datum by XOR.
At offset 8,192 all seven agree. These equations hold for every
cycle, with unrestricted data farther left.

## Which cell carries?

The upper word on rays 0 through 22 is `0x4516f2`, least significant
bit first. Farther right all sites start blank. Below the finite
data patch the initial bit at j is bit (j mod 17) of 3,166. These
backgrounds are fixed independently of the data.

Let P(i) = 1,024 × 2^i. Compare the moving rows at ticks 0 and P(i)
from right to left. Call the rightmost difference J(i). It exists
because after eight ticks the far left period advances twelve places
and no power-of-two multiple of 1,024 returns it. The upper word
returns after 1,024 ticks. Rightmost differences survive every
further tick at exactly the same ray. Doubling the interval cancels
the difference at its leading site, so J(i+1) < J(i).

On the seven-cell example, J(0) = −1. When the write at tick 68
sets A to 1, J(1) = −4 and J(2) = −6. When it sets A to 0,
J(1) = −6. In either case E is the rightmost difference after its
selected time interval at **every** phase. E is complemented and
all rays strictly above it agree. This gives the following finite
checks through tick 524,288 for data `010`.

```sh
python3 -m research quad_wave --selector 1 --taps 10
python3 -m research quad_wave --selector 0 --taps 10
```

| Selector | J(0) through J(9) |
| --- | --- |
| 1 | −1, −4, −6, −8, −13, −15, −16, −18, −20, −23 |
| 0 | −1, −6, −9, −11, −12, −20, −21, −23, −25, −27 |

More generally, for any phase t, compare observations at ticks
t + 1,024m and t + 1,024n. All rays strictly above J(i) agree
**if and only if m and n agree modulo 2^i**. For m ≠ n, the first
difference is J(i) exactly when 2^i divides m−n but 2^(i+1) does
not. This gives a consistent binary register for all precisions.

## Repeated writes deep in the register

For any J(i) = j, the aligned launch time is

```text
8 × ((−10 × (j+1)) mod 17) + P(i) × m
```

If the nonperiodic patch extends down to −w, the bound i ≥ w+756
suffices for all m ≥ 0. The phase aligns a 500-cell stretch of
the left period before the patch can reach it. At later launches
all rays strictly above j return. The command C at j alternates with
m. Name the next three rays B, A, Z. No restriction on their current
contents is needed.

* At offset 130, C flips. If the original C is 0, B flips.
  Otherwise A flips. Z is unchanged.
* At offset 212, relative to the offset-130 row, C and B flip.
  The B just written at 130 chooses which of A and Z flips.
  A flips for B = 1 and Z flips for B = 0.
* At offset 250, original B and A have returned. Z receives the
  chosen value from offset 130 by XOR. C holds the next launch's
  command. Any substitution of this last C also reaches the next
  launch intact in the corresponding diagnostic orbit.

The same four-bit operation runs at the leading word with offsets
68, 154 and 1,024. The seven-cell example uses the first of these
writes. Single-cell tests in Lean establish that changing only B
after the first write reverses the second choice at every later
visit, and that undoing the selected change reverses the answer
at that visit and every sixteen visits thereafter.

A finite initializer can prescribe the four bits at any chosen visit
of a sufficiently deep tap. It works backward on four rays, changing
only their four initial cells. The chosen and all higher tap locations
are unchanged. Deeper taps may move. Recomputing the next location
after each insertion allows any finite list of such inputs, keeping
earlier records intact. The requested reactions recur with a shared
period at their respective offsets. Additional unboundedly many taps
remain on the same row. This is a finite input encoder. It gives no
general instruction for choosing any desired remote location at runtime.

## Checks and scope

```sh
python3 -m research quad_wave --check
python3 -m unittest discover -s tests -p test_quad_wave.py
```

The runner checks 48 ordinary cases and 96 one-edit cases, including
all 16 leading inputs, all 16 inputs on an isolated aligned stretch
of the left background and all 16 seven-cell panel inputs. The
far-window replays check the 250-tick operation. They do not wait
for the very large powers of two in the general return theorem.

The Lean entry point is [WaveMachine](../../../Rule30/Quad/WaveMachine.lean).
[WaveGate](../../../Rule30/Quad/WaveGate.lean) and
[WavePanel](../../../Rule30/Quad/WavePanel.lean) prove the finite local
identities by kernel reduction. [WaveCycle](../../../Rule30/Quad/WaveCycle.lean)
and [WaveFeedback](../../../Rule30/Quad/WaveFeedback.lean) prove indefinite
reuse and the diagnostic effects. [WaveCarry](../../../Rule30/Quad/WaveCarry.lean)
proves the register invariant and unbounded recurrence.
[WaveProgram](../../../Rule30/Quad/WaveProgram.lean) proves the finite input
construction. `Panel.run_all` combines them on one seed.
