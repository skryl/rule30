# A physical cyclic tag write pointer and a local alarm

A four-rule tag system reduces an arbitrarily long word to a
singleton after two sweeps. For every prefix of the data field,
a Rule 30 cell holds the high bit of the current write position
modulo four. The low bit is zero at these boundaries. Reading
the next input updates that physical register. Its final value
is precisely the singleton produced by the two sweeps.

[Parity.fixed](../../../Rule30/PentaParityAlarm.lean) proves that the
fixed word `0010` appears at sites −3 through 0 if and only if
the tag input halts. The same condition is equivalent to the
period-13 oscillator at site 0 breaking. The detector can start at
tick zero on every input. There is no external scheduler or target
time to supply to the detector.

**Scope.** The register implements a finite-state reduction of the
tag dynamics for this input language. The source tape has
unbounded length. Its individual generated zeros, the second
input bank and the logical post-decision loop are accounted for
algebraically. The construction does not implement a physical
FIFO storing an arbitrary growing tape. The decision language
here is even parity, which is regular. Rule 30 universality remains open.

## Two sweeps

For a binary word w, append one zero if necessary to make its
length n odd. Define a bank by replacing each b by `0b00`.
The cyclic tag input has length 8n+4.

```text
bank(w)     0010     bank(bitwise complement of w)
```

Each step deletes one head and advances the phase modulo four.
Only a deleted one appends the corresponding word.

| Phase | Appendant | Role |
| ---: | --- | --- |
| 0 | 0 | Generate a low result |
| 1 | 00 | Advance the write position by two |
| 2 | 1 | Generate a marker or a high result |
| 3 | 0001 | Sustain the loop |


If w contains c ones, the first sweep produces 2c zeros,
a single one and 2(n−c) zeros. The second sweep encounters
the one at phase 0 or 2 according to c modulo two.
[The resulting tape](../../../Rule30/PentaParityScan.lean) at command
10n+5 is exactly `[c mod 2]`. This is phase 3 since n is odd.
A low empties the tape. A high writes `0001`, whose next three
deletions restore the same singleton and phase.
[Halt](../../../Rule30/PentaParityHalt.lean) proves this for all lengths.

## What the physical cells do

The initializer uses the [period-13 relay](../../compass_bell_seven_sound/relay/README.md)
with a fixed high initial contact, each padded input bit exactly
once in its control stream and a constant final one. The finite
patch occupies sites 1 through 13281+8085n, with western period
533 and a blank eastern tail. The installer does not receive c,
the source trajectory, or any halting decision. It uses the
relay's inverse preparation to place the control stream.

At prefix length j, let Q be the current source queue after 4j
deletions. Perform the following measurements on the same orbit.

```text
t = 274 + 195 j
x = 13418 + 8085 n − 90 j
D(j) = cell(t, x)
P(j) = cell(t, x+5)
```

* For j < n the source consumes the block `0 D(j) 0 0`.
  D(j) is the literal input letter at that position.
* [Parity.tracker](../../../Rule30/PentaParityPointer.lean) gives
  (4j + |Q|) mod 4 = 2 P(j). The proof uses bit 4 of a real
  eight-cell packet in the [five-state machine](../../../Rule30/TwoFeedbackFive.lean).
* [Action](../../../Rule30/PentaParityAction.lean) proves
  P(j+1) = P(j) XOR D(j) directly between measured cells.
  The final P(n) equals the sole generated bit at command 10n+5.


At tick 319+195n a single cell at 13399+7995n carries the
complement of P(n). That cell controls the stationary verdict
regardless of any cells farther east. On a halting input the
first clock error is at tick 42431+25350n. Otherwise the
oscillator stays in phase forever. [Alarm](../../../Rule30/PentaParityAlarm.lean)
also proves two causal tests. Flipping only any one D(j) at
its arrival reverses the alarm. Flipping only the final release
cell also reverses it. Normal execution uses no flips.

## Independent checks

| Data | Write phases at prefix boundaries | Generated singleton | First `0010` |
| --- | --- | ---: | ---: |
| 101 | 0, 2, 2, 0 | 0 | 118481 |
| 111 | 0, 2, 0, 2 | 1 | Never |

```sh
lake build Rule30.PentaParityAlarm
make orbit_fast preload_fast
python -m research penta_parity
python -m unittest discover -s tests -p test_penta_parity.py -v
```

The replay runs a separate tag interpreter. It compares every
data letter and write phase with a direct light-cone simulation,
then checks the local detector on every tick through the possible
first break. The proof gives the all-time statement.
