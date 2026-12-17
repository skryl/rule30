# Two computed operands on one Rule 30 orbit

The first decoder computes two independent bits. A second decoder
uses those values in either input position. There is one finite
initial patch with the usual period-155 left background and blank
right background. The detector checks sites 0 and 1 for 01 at every
tick. In particular, no observer releases a waiting operation.

    python3 -m research watch_dual 6 0 1
    python3 -m research watch_dual 6 1 1 1
    python3 -m research watch_dual 2 1 0 --diagnostic

The first argument is a four-bit truth table h. The next two are
bits a and b. A fourth argument supplies an optional fresh bit c.

## Two slots

The initial [load](../load/README.md) uses a longer preparation of
5085 high ticks. This gives the station enough known data for
another decoder. The word to the right at entry may be any finite
word. The commands on the left supply a and b. The first decoder
is always XOR.

| Tick | Site 2 | Other sites |
| --- | --- | --- |
| 5094 | 1 | Site −5 holds a. |
| 5194 | NOT a | Site −5 holds b. |
| 5294 | NAND(NOT a, b) | The first clear begins. |
| 5394 | 0 | The XOR decoder begins. |
| 5600 | q = a XOR b | Site 10 holds r = NOT a. |
| 5700 | 0 | Sites 64 and 100 hold q and r. The runs agree through site 36. |
| 6000 | h(q,r) | Site 10 still holds r. |

All four pairs of slot values are reachable for each starting word.
Only h selects the second decoder. The low register is cleared again
before the second decoder uses the two results. The remaining code
can issue ordinary NAND writes and tests immediately.

The first example uses h = XOR. It takes the pair (1,1) to (0,1),
then remains silent forever. With this opcode, site 10 controls
whether site 2 changes its value. Other opcodes include both projections,
both orders of implication, AND and NAND.

## Combining a computed operand with a third input

Supplying c replaces the second part of the program. Site −5 now
holds c at tick 5600. A NAND write takes the actual bit at site 2
and c. A clear then moves all distinctions beyond site 34. The second
decoder reads the earlier values and writes h(q,c) into site 2.

| Tick | Site 2 | Storage |
| --- | --- | --- |
| 5600 | q = a XOR b | Site 10 holds r. Site −5 holds c. |
| 5700 | NAND(q,c) | The next clear begins. |
| 5800 | 0 | Sites 86, 203 and 242 hold NAND(q,c), q and r. |
| 6100 or 6200 | h(q,c) | Ready for an arbitrary continuation. |

Tables 3 and 6 use the later time. In the second example both
earlier arguments are 1, so q is 0, and c is 1. The XOR result
is 1. The first alarm occurs at tick 6201. More generally this
fixed program computes the parity of three independent input bits,
with permanent silence on every even case.

## A single-site diagnostic

A separate decoder for q AND NOT r allows a stronger check. After
the first load, make diagnostic copies of the row. Complement just
site 2 in one copy and just site 10 in another. For all four operand
pairs, the new decoder writes the expression evaluated on the two
actual cells into site 2 after 400 ticks. It restores the register
invariant and the complete remaining program on all twelve cases.

In the third example the unedited row gives the pair (1,0) at tick
5600 and reports at 6001. Either single-cell change makes the
detector silent forever. The edits are solely comparison experiments.
All ordinary executions use the same unedited orbit throughout.
The theorem concerns the unchanged case and each edit separately.

## Scope and proofs

Import `Rule30.WatchDrive` and open
`Rule30.Watched.Control.Store.Replay.Dual`.

* `prepare`, `Pair.bits` and `reachable` establish the interface and
  reachability of every pair. Its invariant specifies 616 bits.
* `displaced`, `replace`, `track` and `continue_with` handle the
  two-slot transformation, the preserved second slot and subsequent
  accumulator instructions.
* `Third.physical`, `Third.compute` and `Third.parity3` cover the
  three-input circuit, its continuation and exact parity detector.
* `Drive.original`, `Drive.sensitive` and `Drive.consequence`
  establish the diagnostic variant and both single-cell tests.

The second decoder restores the ordinary one-bit accumulator
invariant. It has not been shown to restore the full 616-bit
two-slot representation. Arbitrarily many independent loads and
ordinary writes are possible. Unbounded iteration with both computed
slots still requires a stronger invariant.

The Python checker compares full physical cones with a pulse model
and tests all selectors. The Lean proofs reduce the finite tables
in the kernel and transfer the checks to arbitrary higher data and
arbitrary continuations.
