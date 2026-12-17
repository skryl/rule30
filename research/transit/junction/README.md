# A recurring gate that sends its answer into a carry scan

Choose any of the sixteen two-input Boolean functions f, three input
bits A, B, T and an arbitrary nonnegative integer H. Encode them as
a finite patch with blank tails. Every instruction does the following
on the same Rule 30 orbit.

1. A [three-bit gate](../panel/README.md) writes R = T XOR f(A,B).
2. The next [physical scan](../../watch_head/contact/README.md) tests R. It
   stops here on 1 and continues toward higher storage on 0.
3. A second register reads R and uses it to change two other cells
   conditionally. It reloads all three outputs at its next visit.
4. The complement written by the scan returns as the result of the
   next gate. At every sufficiently high address reached on a scan,
   the same sequence takes place on that address's own clock.

A finite test on the current moving row identifies **exactly** the
instruction boundaries. The truth table itself is present on four
specified rays. The remaining observation dates repeat every sixteen
instructions. The test, the clock and the computation require no
changes to the cells during a run.

The system still counts. Its unbounded state has a rank that increases
by one per instruction. The high part can determine how far a scan
travels, but a general choice of the next memory operation from the
high part remains open. The boundary test supplies no halting criterion.

## One AND gate launches a six-address scan

Ray j is physical site j+t at tick t. Start with just rays 0, 4, 5
high. This is the header for AND. Use a 32,768-tick step with the
shared bit at ray −28. The upper register uses rays −25, −26, −28,
and the lower one uses −28, −29, −31. Each skips a spacer. At rank
31 the inputs are 111 and H = 3.

| Tick | Event | Literal values |
| ---: | --- | --- |
| 1,026,572 | Upper load A,B,T | 111 |
| 1,040,912 | Upper write A,B,R | 110 |
| 1,048,576 | Launch | R = 0 |
| 1,048,590 | Crossing on ray −28 | 1 |
| 1,048,596 | Last crossing on ray −40 | 0 |
| 1,059,668 | Next upper load | 001 |
| 1,059,986 | Lower load R,E,G | 011 |
| 1,073,136 | Next upper write | 001 |
| 1,074,140 | Lower write | 100 |
| 1,092,186 | Lower reload | 100 |

The scan crosses rays −28, −33, −34, −37, −38 and −40.
H changes to 4. The two registers overlap in time as well as space.
The lower load sees the earlier R even though the crossing has
already written its complement. Intermediate values can change.

This example uses an independent short search for the dates. The
uniform theorem below uses a much longer synchronized strip.

## What the machine computes

With d = NOT R, the complete logical step is

    A′ = A XOR d
    B′ = B XOR (d AND A)
    T′ = d XOR f(A′,B′)
    H′ = H + (d AND A AND B).

Thus A′ and B′ are the **values** produced by the lower register.
Their upper copies are obtained by calibrating the next load. No
signal travels from lower rays back to higher rays. In particular
the upper copies cannot respond to arbitrary edits of E and G.

The lower register uses one constant physical instruction throughout.

    R′ = NOT R
    E′ = E XOR NOT R
    G′ = G XOR (NOT R AND E)

The lower operation and its reload work for **all** independent values
of R,E,G and either spacer. Four initial cells can set them at any
chosen handoff while leaving all other initial cells alone. At the
upper load every assignment of A,B,T and its spacer implements the
declared gate. In a separate dependency test, preserving the rays
strictly above T suffices for either T and arbitrary lower tape to
control the physical stop. Replacing the bit at the crossing also
changes the next upper result. These tests establish local dependencies.
The full counting invariant concerns the ordinary encoded trajectories.

For fixed f the [rank](../../../Rule30/TransitJunctionState.lean) is

    N = 8H + 4B + 2A + d.

Every triple and H has a unique rank. The entire row after a step
is the encoding at rank N+1. H increases precisely when all three
low digits carry. Bit k of H is visited exactly when this happens
and 2^k divides H+1. Every requested finite precision of H is
recoverable from the current row alone.

## How to find a step

Write f(0,0), f(1,0), f(0,1), f(1,1) at rays 1 through 4 and put
1 at 0. The [two tag bits](../../../Rule30/TransitJunctionHeader.lean) on
rays 5 and 6 separate the sixteen temporal orbits of the headers.
The nonnegative suffix returns after eight ticks. For level i the
step duration is P = 8·2^i. Use the row at tick PN in the moving
frame as the initial patch. It is blank outside [−2PN,6].

Read the candidate function from rays 1 through 4. Find its level-i
carry ray J by evolving the corresponding header for P ticks and
locating the rightmost change. Test agreement with that header on
rays J+1 through 6. For **every** positive level i and every tick,
this test succeeds exactly at multiples of P. The previous carry
ray changes at odd multiples of P/2, ruling out a shorter return.
The tags rule out accidental agreement with a different program.

For i at least 1,410,050 the uniform instruction theorem applies
to every program. The bound is sufficient and impractical. It comes
from the distance used in the synchronized strip proof. The compiler
checks sixteen possible alignments for each panel. Four recovered
rank bits determine all dates relative to a boundary. The phase
adjustment is an observation rule. Changing f changes the encoding
and the dates used to interpret the orbit.

## Verification

Import `Rule30.TransitJunctionPhysical` for the package. The namespace
is `Rule30.Transit.Junction`.

| Module | Results |
| --- | --- |
| [Train](../../../Rule30/TransitJunctionTrain.lean) | `memory`, `shared`, `visit` |
| [Run](../../../Rule30/TransitJunctionRun.lean) | `Site.logic`, `Site.decision`, `Site.receives`, `Site.recaptured` |
| [Transfer](../../../Rule30/TransitJunctionTransfer.lean) | `Site.transfer`, `Site.handler`, `Site.branch`, `Site.feedback` |
| [Register](../../../Rule30/TransitJunctionRegister.lean) | `captured`, `independent`, `free` |
| [Network](../../../Rule30/TransitJunctionNetwork.lean) | `Site.every_gate`, `Site.ahead`, `Site.adjacent` |
| [Machine](../../../Rule30/TransitJunctionMachine.lean) | `current`, `high_access`, `Site.machine` |
| [Header](../../../Rule30/TransitJunctionHeader.lean) | `unique`, `finite_seed`, `decoded`, `execute`, `trajectory` |
| [Marker](../../../Rule30/TransitJunctionMarker.lean) | `authentic` from Header, `shortest`, `exact_marker` |
| [Compiler](../../../Rule30/TransitJunctionCompiler.lean) | `Compiler.compile`, `Compiler.calibrated` |
| [Physical](../../../Rule30/TransitJunctionPhysical.lean) | `Site.arbitrary`, `Site.tested` |

The short replay checked all 128 program and input combinations on
the AVX-512 runner. It also tested sixteen separate edits of the upper
answer. These are finite checks. The infinite claims use the Lean
proofs, including kernel reductions for the tags and loading delays.

```sh
make orbit_fast
python3 -m research transit_junction --all
python3 -m unittest discover -s tests -p 'test_transit_junction.py'
```
