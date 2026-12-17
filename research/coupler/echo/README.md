# Read 1000 twice at the origin

Sample **site zero on every tick from initialization**. Report when
the last four readings are `1000` and the four readings 33 ticks
earlier were also `1000`. The other 29 samples can be ignored.

An exact 37-bit version has the same first report. Here it is oldest
bit first.

```
1000001101101011010000100001011011000
```

The [receiver](../../../Rule30/CouplerEcho.lean) uses no position other than
zero. Neither the command number nor any clock phase, date or deadline
is supplied to the observer. Both tests characterize eventual exhaustion
of two restricted cyclic tag input families.

## The two-input queue read

Use the [Duo program and input family](../../copper/duo/README.md). There are
arbitrarily many writes before the read, whose command K is fixed by
length. The first two symbols at that command are the original a and b.
The next six symbols have been generated on the run.

This [encoder](../../../Rule30/CouplerEchoCode.lean) uses a phase-two
[NAND gate](../nand/README.md) with no eastern tail condition. It uses
the reference placement directly at shift zero. The only input cells
that vary at a fixed length are at 31−T and 29−T, holding a and the
complement of b. The date T is the same complete return as in Duo.

| Ordinary tick | Physical event |
|---|---|
| T | The rank K+1 tap is at site 31 and reads a. Site 29 reads the transported complement of b. |
| T+2 | Site 29 now holds the **computed NAND** of both operands. It agrees with the guarded read. |
| T+74 | On NAND high, the packet arrives at station zero. The first `1000` used by the receiver starts at T+72. |
| T+108 | The second `1000` ends. This is the first report of both tests. |

On 11 the guard stays absent, the source writes forever and neither
test ever reports. [The result](../../../Rule30/CouplerEchoResult.lean)
identifies the moving queue parse, tap, physical operand cells and
computed wire on the same orbit. It proves the two receiver equivalences
to eventual source exhaustion. The guard predicts that future exhaustion
while the source is still live. Site 29 is a transported operand, with
no claim that it is the rank K+2 tap.

## Why both tests exclude every earlier report

Before the reference reaches zero, the column is blank. Then it follows
a period-13 reference with no `000` until the 31 ticks immediately
before T. That leaves those 31 readings unconstrained. The
[approach proof](../../../Rule30/CouplerEchoBoard.lean) uses the actual orbit
back to initialization.

A proposed first `1000` starting at s forces T ≤ s+34. Its initial
one rules out the blank interval. Its three zeros cannot all be in the
reference interval. Thus the three zeros of the second `1000` would
all be on or after T. If the first triple begins before T, the second
falls in the restored clock, which forbids it. Otherwise the first
triple already needs a clock break. This rules out every earlier
start, also on the permanently quiet branch. The
[packet calculation](../../../Rule30/CouplerEchoPacket.lean) forces both triples
and the intervening readings starting two ticks before packet arrival.

The original [Generated family](../../queue_veto/generated/README.md) uses the same
unshifted reference and the same packet. There it arrives 72 ticks
after the generated tap read, so [both tests](../../../Rule30/CouplerEchoGenerated.lean)
first report 106 ticks after that read on the positive branch.

## Does the computed wire control the alarm?

On a diagnostic copy with a = 1, [invert only site 29 at T+2](../../../Rule30/CouplerEchoSwitch.lean).
Preserve all previous rows, then evolve by ordinary Rule 30. The
[receiver proof](../../../Rule30/CouplerEchoVeto.lean) includes all earlier
samples, even windows crossing the edit.

* For 11 the edit changes the quiet outcome to a first report at T+108.
* For 10 it suppresses every report through T+268, the full interval
  guaranteed by the prepared western clock. The ideal plate with that
  clock extended indefinitely stays silent forever.

A second test covers all four inputs. At T+43 the [carried wire](../../../Rule30/CouplerNandBridge.lean)
at site 8 equals the NAND computed 41 ticks earlier at site 29.
[Clamp site 8 to zero](../../../Rule30/CouplerEchoCut.lean) and leave the rest
of the row intact. This blocks every sparse report through T+268. It
changes exactly one bit in each of the three active branches and leaves
the quiet branch unchanged. These diagnostic edits are separate from
the ordinary detector.

## Verification and scope

```sh
lake build Rule30.CouplerEchoCut
python3 -m unittest discover -s tests -p test_coupler_echo.py
```

[The Python replay](coupler_echo.py) compares the two tests on finite
contact cones with actual unshifted anchor tails. The physical returns
are enormous. Lean proves the full orbit statements.

The observations are autonomous. A general cyclic tag simulation
still needs a sender that can react at an unknown command without
preparing the contact date from the input length.
