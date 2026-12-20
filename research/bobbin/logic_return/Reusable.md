# Rewriting a live test register

The original five-rule source can now build the next operand of a
[cyclic test](Latch.md) from the previous test's result. It can also
switch which register it will test next. The two counters each occur
once on the input. All program words are fixed before either value is
supplied.

[Lean verifies the compiler](../../../Rule30/BobbinLogicReturnReusableResult.lean)
for every finite tree of the following instructions. In the table, a
sweep consumes the entire queue present at its start.

| Instruction | Action | Sweeps |
|---|---|---:|
| X+ | Increment X, continue | 65 |
| Y+ | Increment Y, continue | 65 |
| X− | If X is positive, decrement and branch. Otherwise take the other branch | 65 |
| Y− | Same operation on Y | 65 |
| X? | If X is positive, decrement and continue. Otherwise repeat X? | 58 or 2 |
| Y? | Same guard on Y | 58 or 2 |
| Halt | Clear both registers and leave no highs | 50 |

On a failed guard the whole binary source and cursor return every
two sweeps. The computation remains at that guard forever. Each
successful guard consumes its current control words. A successor
guard uses fresh words already encoded in the old ones. **A back edge
that changes data and restores the controller is still missing.**
This is a source result. Universality and the physical halt signal
for a universal computation remain open.

## Example

The [example](bobbin_logic_return_reusable.py) tests X and selects a
different path at runtime.

```text
                           ┌── positive ── Y? ── X? ── halt
                    X− ────┤
                           └── zero ────── X+ ── X? ── halt
```

Every failed question-mark instruction repeats itself. The source
therefore exhausts exactly when X is zero or when X is at least two
and Y is positive. The zero arm first writes a value into X that
the next guard reads.

| X | Y | Initial bits | Sweeps observed | Binary commands elapsed | Observation |
|---:|---:|---:|---:|---:|---|
| 0 | 0 | 129,147,419,058,970 | 239 | 3,280,554,654,224,270 | Empty word |
| 1 | 0 | 129,147,419,058,975 | 68 | 3,235,753,471,630,925 | Y? repeats |
| 1 | 1 | 129,147,419,058,980 | 126 | 3,235,793,997,458,885 | X? repeats |
| 2 | 1 | 129,147,419,059,005 | 232 | 3,235,794,991,460,150 | Empty word |

These counts include the last low bits draining or a pair of equal
binary states two sweeps apart. The replay shares repeated strings
and applies only the five standard binary appendants. It uses at
most 64,120 concatenation nodes per sweep on these examples.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_reusable --x 2 --y 1
python -m unittest tests.python.bobbin.test_bobbin_logic_return_reusable
lake build Rule30.BobbinLogicReturnReusableResult
```

## How the register returns

Write H(n) = (5^n − 1)/4 and U = `331333133313334`. The active register
holds H(n) copies of U. The other register holds one `1` for each
unit if it is before U or one `2` for each unit if it is after U.

The following histories list the entering cursor at a block in
successive sweeps. The surrounding controller supplies them.

```text
S    0144441114444444111044444444104414444444331
T    1201441124444444111044444444144411444444332
B    444443434444441
```

| Input | Entering history | Exiting history | Output |
|---|---|---|---|
| U repeated five times | S | S | One zero |
| U once | S | T | Empty |
| One zero | B | B | U |

Because H(n+1) = 5H(n)+1, the complete groups deliver H(n) zeros.
One extra U changes the phase of the following control words and
disappears. The B history then makes the H(n) zeros available for
another active test. Other 15-sweep histories convert a zero to
`1` or `2` for standby, or retain it for an ordinary instruction.

This solves the register format problem for all four guard orders.
The three program words can remain dormant using only residues
`1` and `2`. With the active register absent, they simply exchange
these two letters. When it is present, the phase change activates
those words in order. Their descendants provide the next program and
the precise cursor histories above. The final exit cursor of one
sweep is exactly the first cursor of the next.

[Register proof](../../../Rule30/BobbinLogicReturnReusable.lean) ·
[Program words](../../../Rule30/BobbinLogicReturnReusableBanks.lean) ·
[Both register orders](../../../Rule30/BobbinLogicReturnReusableFrame.lean) ·
[Format conversion](../../../Rule30/BobbinLogicReturnReusableLink.lean) ·
[Instruction semantics](../../../Rule30/BobbinLogicReturnReusableProgram.lean)
