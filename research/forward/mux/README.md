# Fresh raw writes address a second persistent pair

One finite patch supports two pairs of independently initialized
raw records. A write changes exactly one bit of the first pair. The
next operation uses that fresh bit in the decision to change the
second pair. At most one bit of the second pair changes. **All four
answers return simultaneously at a later load.** These rules keep
holding for every visit.

On the same orbit there is a multiplexer with three literal inputs
and a literal accumulating output. Its changing answer feeds the
[unbounded sequence of carries](../quarter/README.md).

[Physical statements](../../../Rule30/ForwardMux.lean) ·
[Register update](../../../Rule30/ForwardMuxMachine.lean) ·
[Verified tables](../../../Rule30/ForwardMuxProof.lean) ·
[Multiplexer](../../../Rule30/ForwardMuxGate.lean) ·
[Upper carries](../../../Rule30/ForwardMuxCascade.lean) ·
[Replay](forward_mux.py)

## A run in full

Ray j is ordinary site t−j at tick t. Place `0x4f3629b9c5b9` in
the initial row with ray zero in the low bit, and leave both tails
blank. This low prefix also occurs 1,588 ticks into the seed 6953
from [Forward Register](../register/README.md). The raw records are
L and R on rays 49, 50 and Z and D on rays 51, 53. Ray 52 is free
scratch space. No reading or writing device acts on the row after
initialization.

| Write | Phase | LRZD at write | Reload | LRZD at reload | Cells changed by next write |
| ---: | ---: | --- | ---: | --- | --- |
| 0 | 0 | 0000 | 314 | 0000 | R |
| 9,760 | 1 | 0100 | 9,764 | 0100 | R and Z |
| 21,788 | 2 | 0010 | 21,828 | 0010 | R and D |
| 29,052 | 3 | 0111 | 29,416 | 0111 | L |
| 32,768 | 0 | 1111 | 32,968 | 1111 | R and Z |
| 42,528 | 1 | 1001 | 42,840 | 1001 | R and D |
| 54,556 | 2 | 1100 | 54,774 | 1100 | R and D |
| 61,820 | 3 | 1001 | 61,880 | 1001 | L and Z |
| 65,536 | 0 | 0011 | 65,850 | 0011 | R and D |

At tick 9,760 the new R is 1. It returns four ticks later and
selects Z. The write at tick 21,788 changes Z and restores R to 0.
With L still 0, the new R now selects D and leaves the new Z intact.
A comparison changing just R at either write reverses the next
destination. These comparisons are separate runs.

## Rules for arbitrary data

The phase is determined by the two literal bits on rays 46 and 47
at the write. Each row in this table acts on the four recorded
values at that write. The same four values return at the load.

| Phase | 46,47 | Ticks to next write | First pair | Second pair |
| ---: | --- | ---: | --- | --- |
| 0 | 10 | 9,760 | Toggle R | If L toggle Z, otherwise toggle D when Z is 1 |
| 1 | 00 | 12,028 | Toggle R | If R toggle Z, otherwise toggle D |
| 2 | 11 | 7,264 | Toggle R | If L differs from R toggle Z, otherwise toggle D |
| 3 | 01 | 3,716 | Toggle L | If L toggle Z, otherwise toggle D when R is 0 |

The observation delay between write and reload can be computed
from just the phase and the two fresh first-pair cells.

| Phase | LR = 00 | LR = 10 | LR = 01 | LR = 11 |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 314 | 48 | 310 | 200 |
| 1 | 6 | 312 | 4 | 296 |
| 2 | 40 | 104 | 16 | 218 |
| 3 | 4 | 60 | 364 | 62 |

The delay is a sampling convention. Rule 30 runs continuously.
All write dates are fixed. The [load proof](../../../Rule30/ForwardMuxCycle.lean)
also covers every legal state at the load with arbitrary higher
cells. The register can be used again without restoring an external
reader. The [comparison theorem](../../../Rule30/ForwardMuxControl.lean)
tests the very bit selected by the preceding first-pair write. In
phases 0, 1 and 2, reversing only that bit reverses the address.
In phase 3 it reverses the decision to change D when L is 0.

## A simultaneous three-input multiplexer

At ticks 2,860 + 32,768k, read the same four physical rays as
A, B, C and H. These offsets sample a different part of the orbit.
Their accumulator satisfies

```text
H at the next sample = H XOR (if B then C else NOT A).
```

The four inputs are independently settable. A comparison reversing
A changes the next H exactly when B is low. Reversing C changes H
exactly when B is high. Reversing B changes H exactly when A and C
are equal. The scratch bit and the entire upper continuation are
arbitrary.

After sixteen writes or four multiplexer updates, ray 53 reverses
and every lower ray returns. Thus 53 is precisely the first changed
ray of period 131,072. Every fourth multiplexer answer controls a
higher conditional write up to a fixed polarity. The same orbit
contains the entire unbounded sequence of subsequent transfers.

## Remaining limit

The four-register machine has an exact finite period. The phase
sequence repeats every four writes, and even the whole prefix
through D returns after 32 writes. Higher transfers cannot control
this lower prefix. Unbounded addresses alone give no general way
to access and update arbitrary old records. Universality remains
open.

## Verification

The [packed simulation](../../../Rule30/ForwardMuxBatch.lean) represents
each 54-cell prefix in a 56-bit lane with two zero guards. Its
equivalence to ordinary Rule 30 is proved. The Lean kernel checks
each phase, all input and scratch assignments, each reload and the
multiplexer cut. For the 12,028-tick phase, Lean proposes one
intermediate numeral and verifies the transitions on both sides
of it. No unchecked result enters the proof. The closed transition
and prefix causality then prove indefinite execution.

The independent native replay checks 2,048 writes, 256 multiplexer
visits and 768 individual input changes. The Python test also uses
the ordinary physical light cone when `orbit_fast` is built.

```sh
make orbit_fast
python3 -m research forward_mux --native
python3 -m unittest discover -s tests -p 'test_forward_mux.py'
g++ -std=c++17 -O3 -march=native tests/native/forward_mux_replay.cpp -o /tmp/mux
/tmp/mux
```
