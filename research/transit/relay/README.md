# Sixteen gates that issue a recurring memory command

Three literal inputs, **any two-input Boolean function** and an
independently chosen natural number H fit on a finite Rule 30 patch
with blank exteriors. The gate writes

    B = T XOR f(U,V).

It restores U and V at the output. A moving pattern then signals
the first decision to **hold H if B is zero or increment all of H
if B is one**. This can launch an arbitrarily long carry. The
program cells return every 256 ticks, and the new T used in the next
evaluation depends on the preceding result.

All sixteen gates share a physical continuation. They occur in a
fixed order on the same orbit. Choosing a gate selects an entry
point and a coding of the three inputs. The decisions after the
first alternate predictably. The program has no instruction pointer
directed by H, and the marker is a recurring decision signal.
Universality and a general halting criterion remain open.

## An AND gate and a three-bit carry

Start with U,V,T = 1,1,0 and H = 3. Set gate 8, whose truth table is
AND. A ray j denotes physical site j+t at tick t. Three cells at
rays 3, 1 and 0 supply U, V and T. The code is packed from ray zero
upward, low bit first.

| Start | Code | UVT | Output tick | B | H after round |
| ---: | --- | --- | ---: | ---: | ---: |
| 0 | 42f22a | 110 | 200 | 1 | 3 |
| 256 | 42f223 | 011 | 456 | 1 | 3 |
| 512 | 42f229 | 101 | 712 | 1 | 4 |
| 768 | 42f220 | 000 | 968 | 0 | 4 |

At tick 715 the decision marker appears for the first time.
Ray zero is low, so the scan passes. At tick 717 that ray holds
the gate answer again. The scan visits high rays −6, −9 and −10,
writing the complements of the low three bits of 4. The entire
row at tick 768 is the encoding for UVT = 000 and H = 4.

A diagnostic replay changes just the computed bit at tick 200.
The marker still arrives at tick 715, but ray zero is now high and
the scan stops there. The proof of this dependency permits arbitrary
cells to the left at the time of the edit. Only ordinary unedited
runs are asserted to preserve the coding of H.

    make orbit_fast
    python3 -m research transit_relay --gate 8 --bits 110 --high 3

## Literal inputs and output

The instruction number g stores f(u,v) at bit u + 2v. The
[program table](../../../Rule30/TransitRelayProgram.lean) gives a word W
and a delay d between 7 and 227 ticks. Each program comprises
the twenty fixed cells on rays 0 through 22 other than the three
data sites. Beginning with a blank right exterior, the following
maps hold with **every** lower tape, even an infinite one.

| At entry | At tick d |
| --- | --- |
| W + 8U + 2V + T | 0x43a4a4 + 8U + 2V + B |

For any two programs with delays d ≥ e, the second entry occurs
d−e ticks after the first. Both operands are the same and the
target has been XORed with the difference of their truth tables.
All entries leading to a common output preserve the same H.

For a fixed program the next entry is 256 ticks later. Define
C = U AND NOT V. The simultaneous updates are

    U′ = NOT U
    V′ = V XOR NOT U
    T′ = B XOR C XOR f(U′,V′)
    H′ = H + (C AND B).

The new evaluation therefore produces B XOR C. Until a decision
the same result is available every round. The decision complements
it for the next sequence.

## Markers tested on every tick

A marker word is read in the same low-bit-first order. Lean proves
the exact times on all ordinary runs of the encoding.

| Rays | Word | Meaning |
| --- | --- | --- |
| 5 through 9 | Five-bit tag | Identifies g at a program entry |
| 4 through 14 | 0x24a | Common output, first at tick d and then every 256 |
| 4 through 12 | 0x183 | Scan launch, three ticks after an output |
| 1 through 12 | 0xc18 | Scan has reached ray zero, first decision and then every 1,024 ticks |

At a decision the complement of ray zero is the gate answer.
The first decision occurs at d + 3 + 256(3 − J), where
J = U + 2(U XOR V). There are no earlier occurrences. The proof
uses this calculation to verify the literal pattern test.

## How H is stored and changed

The rank of an input is

    N = 8H + 4B + J.

Place `0x781830` at rays 0 through 22 on an otherwise blank row.
Take its frame after 256N + 253 − d ticks as the initial patch.
Each round increases the rank by one. From each program's rank
zero, every triple and every upper word occurs on a single orbit.

The [nearest-one scanner](../../watch_head/contact/README.md) starts at ray 4
with period 256. Three ticks after the gate output its row is the
scanner's exact encoding of N. The first three storage rays are
3, 1 and 0. For high address i take the rightmost difference between
the seed and its frame after 2,048 × 2ⁱ ticks. The resulting high
addresses decrease strictly, with no finite bound.

* The gate, U,V,T and the first m high readings recover H modulo
  2ᵐ from the current entry, without knowing the rank or elapsed
  time. All finite high words are available for each gate and triple.
* At the first decision, high address i is visited exactly when
  B = 1 and 2ⁱ divides H+1. The old and new bits are literal up to
  complement. The crossing output is read on the next visit.
* Each complete higher quotient increments if its address was
  visited and stays unchanged otherwise. Between visits raw cells
  can change. A long scan can overlap later commands.

The whole integer trajectory is conjugate to increment. A gate
may route its result into an unbounded carry, but the higher data
cannot change the lower program in this frame.

## Verification

Import [TransitRelayTransfer](../../../Rule30/TransitRelayTransfer.lean).
The main theorems in `Rule30.Transit.Relay` include `complete`,
`Ready.into`, `Ready.issue`, `State.forever`, `State.current`,
`State.first`, `State.command`, `State.hit`, `State.reuse` and
`State.transfer`. The [Python replay](transit_relay.py) independently
derives the program entries from a compact seed. Tests cover all
128 program and input combinations, complete sample rows, every
ordered handoff, native deep scans and separate diagnostic edits.

    python3 -m unittest discover -s tests -p 'test_transit_relay.py'
