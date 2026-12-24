# Four recurring instructions at every growing register

One high cell on a blank Rule 30 row suffices. Infinitely many
disjoint ten-cell controllers appear on that same orbit. Each
executes **hold, invert, set and clear**, over and over. Every
instruction reads the previous tick's result. A set or clear decides
which kind of operation a neighboring register performs next.

A [computed comparison](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBank.md)
or a deep input bit can also drive this controller. Reversing the
result changes at least one instruction in **every seven consecutive
ticks**, from the instant of loading. The same rules apply at
arbitrarily high ranks generated later on that orbit.

## The ten physical cells

Ray j at tick t means site j−t. The controller runs west one site
per tick. Its first bit Q sits on a register tap k. For the source
clock, let P be its half-period. From the indicated start onward,
Q complements every P ticks, k−1 stays low and k+1 stays high.
P is an even power of two. Nothing is required of the eastern
continuation.

```text
ray       k  +1  +2  +3  +4  +5  +6  +7  +8  +9
cell      Q   1   Y   a   b   c   u   v   R   M
                                   └───┘   ↑   ↑
                                 command   └─→ next gate

Y′ = NOT Q
R′ = u XOR (v OR R)
M′ = v XOR (R OR M)
```

| u v | Digit | R′ | Operation |
|---|---|---|---|
| 00 | 0 | R | Hold |
| 10 | 1 | NOT R | Invert |
| 01 | 2 | 1 | Set |
| 11 | 3 | 0 | Clear |

All four [Weft](../stripe_weft/) operations occur in **every**
interval of 2P+18 ticks beginning after the start. After a set,
M″ is NOT v′ independently of M′. After a clear, M″ is v′ XOR M′,
so it retains the distinction between the two possible old values.
These [writes and decisions](../../../Rule30/CouplerStripeQuartetGate.lean)
happen on consecutive ordinary ticks. No clock selects operations.

[Convergence](../../../Rule30/CouplerStripeQuartetSync.lean) takes
at most 8(2P+20) ticks. Two rows with the same Q stream then agree
on all ten cells regardless of the other initial bits.
[The command stream](../../../Rule30/CouplerStripeQuartetPeriod.lean)
has exact eventual period 2P. Two adjacent traces recover another
trace to the west by reversing the local equation. Seven consecutive
commands therefore recover the starting Q. A putative shorter
period would also be a period of Q, contradicting its half-period
complement. The positive pulses that force convergence also keep
different [controllers](../../../Rule30/CouplerStripeQuartetEngine.lean)
at least ten cells apart.

## Why no instruction can go missing

After one tick, cells k+3 through k+7 form a five-bit state driven
by Q from the preceding tick. Pair it with the corresponding state
P ticks later. These two states receive opposite inputs, giving a
graph of 1,024 possibilities with two successors per vertex.

For each candidate missing command, delete every vertex issuing it
in either copy. Each remaining path can be trimmed by nine edges
at either end to remove short dead ends. A finite certificate bounds
the surviving path endpoints in each of the six distance classes
modulo six. After a displacement of two or four modulo six, the
first component of an endpoint cannot equal the starting second
component. At distance P **they must be the same physical state**.
This contradiction proves the interval bound. It also works for
any P congruent to two or four modulo six.

[The checker](../../../Rule30/CouplerStripeQuartetPair.lean),
[the path induction](../../../Rule30/CouplerStripeQuartetPath.lean)
and [the covering theorem](../../../Rule30/CouplerStripeQuartetCover.lean)
use kernel-checked finite calculations. Python generates candidate
tables. The proof checks every vertex and both possible inputs.
The [physical reduction](../../../Rule30/CouplerStripeQuartetRaw.lean)
uses the actual Rule 30 update. No finite sampling assumption is
needed about the behavior of Q.

## Examples

These are ordinary forward replays. The periods are printed from
the indicated start plus the general convergence bound.

| Initial row | P | Tap | Target | Start tick | Repeating instructions |
|---|---:|---:|---:|---:|---|
| Single high | 2 | 8 | 16 | 17 | 1023 |
| Single high | 4 | 29 | 37 | 117 | 11320002 |
| Single high | 8 | 400 | 408 | 3,201 | 1001103121120100 |
| Comparison 2 ≤ 1 | 4 | 30 | 38 | 2,331 | 10302301 |
| Comparison 1 ≤ 2 | 4 | 30 | 38 | 2,331 | 23011030 |

```sh
lake build Rule30.CouplerStripeQuartetResult
make orbit_fast
python3 -m unittest tests.python.coupler.test_coupler_stripe_quartet
python3 -m research.coupler.stripe_quartet.coupler_stripe_quartet single
python3 -m research.coupler.stripe_quartet.coupler_stripe_quartet compare
python3 -m research.coupler.stripe_quartet.coupler_stripe_quartet pin
```

The [infinite result](../../../Rule30/CouplerStripeQuartetResult.lean)
gives instruction periods with no uniform upper bound on one orbit.
Each individual controller eventually runs periodically. Its
instruction order follows the tap. There is no compiler here for
an arbitrary sequence, and the higher registers cannot directly
write back to earlier rays. Rule 30 universality remains open.

The [loaded-word comparison](CARRY.md) uses a single target to
distinguish all inputs. The [extension to every rank](SIGNAL.md)
shows how a changed cell in the initial row alters later memory
operations even at arbitrarily high addresses.
