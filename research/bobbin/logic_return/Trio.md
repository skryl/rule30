# Three-way arithmetic on one population

The five-appendant source can now choose **three independent affine
instructions** from a number's low base-five digit. Let U be the
seven high residues `0013223`. Store N copies followed by one common
program and use write cursor zero.

For N = 5x + r, with r equal to 1, 3 or 4, the result is

```text
U repeated (2^a · 3^b · 5^c)x + d times, then the next control word
```

Each low digit has independent nonnegative parameters a, b, c and d
and its own next word. The source finishes with cursor zero at a
sweep count shared by all three inputs. The first [two-way arithmetic
call](Factor.md) used a different representation. Digits 0 and 2 are
outside the contract here. The controller emits the continuation
supplied to its compiler. A reusable program must still regenerate
its own controls.

## Example

One common program takes 139 sweeps. Each input below has the same
quotient x = 5. Only the number of U blocks changes.

| Input N | Low digit | Instruction | Output count | Program marker | Binary commands |
| ---: | ---: | --- | ---: | --- | ---: |
| 26 | 1 | 3x + 2 | 17 | `04` | 40,707,839,600 |
| 28 | 3 | 2x + 1 | 11 | `44` | 38,524,658,690 |
| 29 | 4 | 6x + 3 | 33 | `14` | 32,323,176,210 |

The [replay](bobbin_logic_return_tail_trio.py) uses a compressed
representation of the initial binary word and its descendants.
It applies the original five appendants and checks every final high
and the final cursor. The markers are arbitrary continuation words.
They have no intrinsic halt meaning.

## How three different words fit in the same controller

The low digit consumes one, three or four copies of U and leaves
one high `2` per complete group of five. This supplies the common
input needed by the doubling, tripling and quintupling instructions.
The multiplication factors can differ on each branch. The shorter
branches idle on 2 until they can all turn each high into U in the
same 18 sweeps. The selected program supplies the additional d copies
and the corresponding continuation.

Two fixed adapter words convert the three possible cursor histories
into the seven-sweep signals `0144320`, `1123300` and `2230100`, then
restore the required exit histories. The selector between them uses
six kinds of packets. Each packet leaves the first six phases of its
input signal unchanged. Three packets produce only strings of threes.
A 3 advances the write cursor and emits nothing. These three packets
can therefore set the seventh phase separately on all three branches.

| Packet | Phase change on 014432 | On 112330 | On 223010 |
| --- | ---: | ---: | ---: |
| 0 | 2 | 1 | 2 |
| 1 | 2 | 0 | 3 |
| 2 | 0 | 1 | 1 |

The determinant is 1 modulo five. The other three packets each insert
one high on a single branch. Bracketing the insertion with phase
changes lets it emit any desired residue and restores the signal for
the next packet. Concatenating instructions emits arbitrarily long
independent output words.

[Trio.choose](../../../Rule30/BobbinLogicTailTrio.lean) verifies all
15 single-symbol programs and arbitrary concatenations. The
[gate proofs](../../../Rule30/BobbinLogicTailTrioGate.lean) check
the divider paths and the two adapters. Finally
[Trio.binary](../../../Rule30/BobbinLogicTailTrioCall.lean) proves that
the controller makes the histories occur on the binary source itself.

```sh
lake build Rule30.BobbinLogicTailTrioCall
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_trio
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_trio --count 29
```

## Erasing a register of unknown size

An arithmetic branch can instead discard its entire quotient. Each
remaining 2 becomes five copies of 2. Phase 2 converts these to five
copies of 3. Consuming the five threes advances the write cursor by
exactly one full circuit, leaving no high. This works for any number
of groups in the same 39 sweeps.

The controller then emits one of two continuations. An empty word
leaves only trailing zeroes, so the binary source drains. A single
high 0 at cursor zero is a fixed state and survives forever.
[Branch.erase and Branch.run](../../../Rule30/BobbinLogicTailTrioBranch.lean)
verify the local operation, including its common clock with the
arithmetic branches. [Branch.halts](../../../Rule30/BobbinLogicTailTrioEnd.lean)
checks the all-time outcome for any finite-state program that reaches
a terminal instruction within the compiled depth. This criterion is
intrinsic to the binary source. Transporting it to a Rule 30 alarm
is a separate obligation.

The [terminal replay](bobbin_logic_return_tail_trio_end.py) uses low
digit 3 to map 5x + 3 to x + 3. Low digit 1 drains the source and low
digit 4 keeps it alive. The same two-call program on two different
inputs demonstrates both outcomes.

| Initial count | Updated count | Binary outcome | Sweeps to terminal state |
| ---: | ---: | --- | ---: |
| 18 | 6 | Drains | 196 |
| 33 | 9 | Survives forever | 196 |

```sh
lake build Rule30.BobbinLogicTailTrioEnd
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_trio_end
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_trio_end --count 18 --depth 2
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_trio_end --count 33 --depth 2
```
