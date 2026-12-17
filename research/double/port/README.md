# Two signed writes on 28 rays

Every 64 ticks a four-bit phase A and two signed registers B and C
supply the following command. A table M has one bit at each phase.
Every expression on the right uses the old values.

```text
A′ = A − 1 modulo 16
B′ = B − [A ≠ 0]
C′ = C − ((B mod 2) XOR M[A])
```

The [port](double_port.py) encodes A and both parities. Its 28 rays
move one site right per tick. Ray 0 is the leftmost. Higher rays
start blank and the cells below the port are unrestricted. The
[physical proof](../../../Rule30/DoublePortPhysical.lean) covers every command.

* At launch, ray 1 holds B parity. Rays 10 and 7 give A's two low
  bits. Ray 4 at tick 19 and ray 2 at tick 10 give the next two bits.
* At tick 63, B parity is present again. The OR of rays 2 and 3 is
  exactly the nonzero test of A. One ordinary tick writes the new B
  parity and restores the full port for the next command.
* For the default table `0x64e5`, ray 0 at ticks 27 and 91 gives
  the old and new C parity. Starting with even B and A zero, flipping
  only ray 2 selects A eight instead. The old parities agree and
  both new parities reverse. This [comparison](../../../Rule30/DoublePort.lean)
  uses two initial rows.

## All 65,536 tables

The table chooses the encoding and the read time. Its 16 bits occupy
a [separate physical prefix](../../../Rule30/DoubleStored.lean) in the full
signed encoding. A reader locates this prefix from the right edge
and samples site zero every eight ticks on a clock independent of M.
The 28-ray port alone carries just the phase and the two parities.

Write D for M XOR `0x64e5` and let t be the parity of the number
of set bits in D. Initialize f(0) to zero. For phases
1 through 15 take `f(a) = f(a−1) XOR D[a] XOR t`. Encode C parity in
the original port after XOR with f(A) and, when t is set, B parity.

Between commands the correction changes by exactly D[A], including
at the wrap. The [readout](../../../Rule30/DoublePortMaskRead.lean) finds the
uncorrected C parity on ray 0 at an offset from 0 through 8 determined
by A and M alone. After 16 commands A returns with opposite B parity.
Each C debit on the next pass complements its earlier value. Thus
[32 commands](../../../Rule30/DoublePortMaskState.lean) always subtract 30 from
B and 16 from C. The port cannot select an independent instruction
from the high digits of either signed register.

At launch, exactly eight phases let a one-cell B change preserve old
C parity and reverse the next C parity. For the default table these are
0, 2, 3, 4, 6, 7, 9 and 13. An odd number of table changes exchanges
that set with its complement. [Lean proves](../../../Rule30/DoublePortMasks.lean)
that any injective C parity recoding on this same A and B layout
differs from the given one by at most a global complement.

## Single-cell writes in every phase

Allowing a few ticks before the change covers **all 16 phases** for
every table. At the short C reading, the two words with opposite B
parity agree on ray 0 and everywhere above ray 1. Flipping ray 1
therefore selects the other B input. After the remaining ticks both
output parities reverse and the next command starts normally.

The [window proof](../../../Rule30/DoublePortWindow.lean) gives two further
choices. `window(a, mask)` finds a tick by 26 when both input parities
are visible side by side. Phase 7 of table `0x64e7` needs all 26 ticks
under this encoding. Alternatively, `pair_time(a, mask)` chooses
tick 21 when `[A mod 8 = 4] XOR t` holds and tick 23 otherwise. Ray 3
is always high at tick 21, so the next two ticks toggle ray 0 exactly
when rays 1 and 2 agree. The two candidate times thus cover opposite
cases. Their raw bits may have inverted polarity.

These interventions compare two evolutions of the port. They do not
provide an autonomous writer or update the separately stored zero reports.

## Two digits and both borrows on 30 rays

Two additional rays below the 28-ray port give a
[30-ray encoding](../../../Rule30/DoublePortWide.lean). On the new numbering
the old rays move up by two. With A and B zero the four seeds have
the two low C digits on rays 1 and 0 respectively. Each generates a
64-command orbit. The [signed translation](../../../Rule30/DoublePortLift.lean)
extends these orbits to every mask.

The [read times](../../../Rule30/DoublePortWideRead.lean) depend only on A
and the mask. Read B's second bit on ray 1 by tick 46 and C's second
bit as the XOR of a ray 0 sample and a ray 1 sample by tick 39.
The [command theorem](../../../Rule30/DoublePortWideCommand.lean) proves that
each second bit toggles exactly when the corresponding debit is one
and the old low bit is zero. The next 30 rays encode the new state.
At fixed mask two words coincide exactly when A and both amounts
modulo four agree. [Higher precision](../depth/README.md) uses a moving
record below these rays and reads the age from period doublings.

## Replay and independent search

```sh
lake build Rule30.DoublePortWindow Rule30.DoublePortWideCommand
python3 -m unittest discover -s tests -p test_double_port.py
g++ -O3 -march=native -std=c++17 tests/native/double_port_search.cpp -o /tmp/double-port
/tmp/double-port --search
```

The [native replay](../../../tests/native/double_port_search.cpp) checks 4,194,304
commands. The optional search fixes A zero and B even at launch.
Ray 0 cannot affect higher rays. Of the 2²⁶ possible higher words,
157 follow the required B parity schedule and return in 32 commands.
Only two admit a common tick within each command where the old B
parity and the correct OR feed the write. They are the same trajectory
at different phases, up to complementing ray 0.

For the tick-63 layout, a **single constant** C read delay must be
27 modulo 64 to give the B-dependent debit on every phase. The 32
such delays modulo 2,048 give 32 distinct tables.

The search also checks why one changed ray cannot rewrite an entire
[stored row](../../../Rule30/DoubleStored.lean) with the same table. The right
edge fixes the first report date. Four commands earlier, ray 0 starts
at site −48. After 48 ticks the prefix begins, adding the same low bit
to both rows each tick. The highest differing ray stays fixed, so we
can start with equal A, opposite B parity and arbitrary C parities.
Each finite right section evolves by a permutation. Scanning one
joint period covers all signed dates. At launch, 22 cells below the
port already rule out a difference on ray 1 alone. With 35 cells the
same holds at every offset from 0 through 26. Both searches are
finite experiments separate from the Lean proofs.
