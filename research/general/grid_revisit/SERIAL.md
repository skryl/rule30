# A delayed command reaches an arbitrary-width operand

The [two-bit cycle](SUBTRACT.md) has a different western attachment
that sends a command into a serial arithmetic circuit. The bit first
travels right in moving coordinates at a constant ray. At contact
the operation starts moving left. The operand can have any finite
width. Its initializer does not need the command value.

## Where the two signals meet

Write `D = 55318 + 36720*k`, where the request is at record `4*k`.
At tick D the signal reaches ray `J = −57928`. Here a ray r means
physical cell `r+t` at tick t. The wake contains the command C
at ray J+19. Both alternatives present exactly the same pair of
effective inputs to their western neighbors for another 14 ticks.
At tick D+14 the two raw cells on J and J+1 read `0,C`.

The 18 cells beginning on J take these values with the low bit
on the left.

| C | Possible raw windows | Nine effective pairs |
|---|---|---|
| 0 | 0x05B20 | 001212220 |
| 1 | 0x1A842 or 0x3A842 | 121220212 |

To obtain the last column, read two cells on J and J+1 at each
of nine consecutive ticks, advancing one physical site to the
right per tick. Encode `00`, `01`, and either `10` or `11` as
0, 1 and 2. [Front](../../../Rule30/GridRevisitPhaseForkWakeSubtractFront.lean)
checks all 128 possible continuations beyond the known high pulse.

## What comes from the west

A pair of cells `a,b` approaching a control pair `p,q` produces the
next pair `a XOR (b OR p), b XOR (p OR q)` one site to the left.
Consequently the western operand can be fitted separately. Its digits
supply one pair per tick. Each digit 0, 1, 2 or 3 denotes 00, 01, 10
or 11 respectively. The encoder fits the desired pair sequence at contact,
then runs the western evolution backwards to obtain the initial cells.

This is one calculation at initialization. During the simulation,
only ordinary Rule 30 updates are used. The inverse calculation
depends on the desired operand and the earlier boundary pairs.
The earlier pairs are independent of C.

For any base a and a patch of n cells, the very same patch works
for every `k = a + 2^n*m`. The initial 68-tick clock acts by a
unitriangular permutation on these n rays, so repeating a block
of 36,720 idle ticks 2^n times restores them all. The gap is a
sufficient upper bound. The [delay proof](../../../Rule30/GridRevisitPhaseForkWakeSubtractDelay.lean)
and [release theorem](../../../Rule30/GridRevisitPhaseForkWakeSubtractPort.lean)
give common periodic exteriors and show that one request site
selects the member of this progression.

## Operations

Each enabled stage subtracts one modulo the operand width.
The physical outputs include the individual difference bits
and each stage's final borrow. Later stages consume earlier results.
All operands below are written low bit first.

| Replay mode | Successive enables | Routing instruction |
|---|---|---|
| single | C | Three input pairs per bit |
| copy | C, C | Five extra cells at D |
| opposite | C, !C | Six extra cells at D |
| second0, second1 | !C, selected second bit | Fourteen extra cells at D |
| one | C, 0, 0 | 03000033303303 |
| two | C, 0, C | 00330333330000 |
| middle | 1, C, 1 | 230002130 |
| both | 1, C, C | 00002300002130 |

The double modes add the listed pad before contact. The three-stage
modes use ten pairs per operand bit and a five-pair trailer. For
`two`, write `t = D+14`, `j = J+t` and `u = 14+10*width`. For
any positive width, the following are raw cells.

| Tick | Site | Meaning |
|---|---|---|
| t | j+1 | C |
| t+u+2 | j+1−u | C AND operand equals zero |
| t+u+11 | j+4−u | 0 |
| t+u+13 | j+4−u | C AND operand equals one |

Changing just site j+1 at contact redirects both tests. The
other cells and the program remain unchanged. The original run
does not require a change. These are timed flags. Excluding every
later accidental match at a stationary detector remains a separate
task.

```sh
make orbit_fast
python -m research.general.grid_revisit.grid_revisit_phase_fork_wake_subtract_serial 1000 1 1
python -m research.general.grid_revisit.grid_revisit_phase_fork_wake_subtract_serial 1000 1 1 --flip
python -m research.general.grid_revisit.grid_revisit_phase_fork_wake_subtract_serial 010001 0 1 --mode middle
```

In the first example the raw control arrives at site 34,125 at tick
92,052. The successive values are 0, 0, 15 and the final flags are
0, 0, 1. The diagnostic changes the control after sampling it. The
operand then remains one and all three flags are zero.

## Re-arming after another instruction

A general control port guarantees a raw `0,C` pair and the incoming
program. It need not satisfy any of the special 18-cell windows
above. A 17-pair prefix `03033303033303303` re-arms the same
`C,0,C` three-stage operation from this weaker input. More generally,
a 20-pair instruction can select any ordered pair of the five settings
000, 100, 010, 001 and 101. A separate 20-pair constant arms all
three stages. These instructions can follow a previous operation on
the same orbit.

The search tracks sets of possible raw values for each pair and
allows all combinations of neighboring sets. Lean verifies that
each successful word drives these sets to a unique effective
nine-pair state. Starting the search with eight unknown pairs avoids
relying on a specific eastern continuation.

```sh
python -m research.general.grid_revisit.grid_revisit_phase_fork_wake_subtract_search
```

* [Single](../../../Rule30/GridRevisitPhaseForkWakeSubtractSingle.lean),
  [double](../../../Rule30/GridRevisitPhaseForkWakeSubtractDouble.lean),
  [triple](../../../Rule30/GridRevisitPhaseForkWakeSubtractTriple.lean)
  and [zero/one tests](../../../Rule30/GridRevisitPhaseForkWakeSubtractTests.lean)
  connect the circuits to the delayed wake.
* [Mask proof](../../../Rule30/GridRevisitPhaseForkWakeSubtractMask.lean),
  [reset](../../../Rule30/GridRevisitPhaseForkWakeSubtractReset.lean) and
  [selection](../../../Rule30/GridRevisitPhaseForkWakeSubtractSelect.lean)
  work after arbitrary previous instructions.
* [Chaining](../../../Rule30/LampStopBorrowTripleChain.lean)
  passes a selected operation result to the next command. Each such
  chain here still has a finite operand and program. This does not
  establish Turing universality.

The [moving zero test](HOLD.md) uses the serial launch to detect a
computed Hamming count while retaining its value in the same trace.
