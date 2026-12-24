# Use two results of a write to choose the next destination

An [addressed write](README.md) returns an address c and an updated
first record a. A second receiver can now compute **any Boolean
function f(c,a)** directly on those two sites and pass its answer
to a further write. At the final write, P changes exactly when
the answer is 1 and Q changes exactly when it is 0.

For example, use fresh mode on a first pair P = 1, Q = 0 and
supply a low address. The first write changes Q to 1. It sends
c = 1 and a = 1. A NAND receiver therefore sends 0 and the next
write changes Q. Start instead with P = 0, Q = 0. The first write
sends the same c = 1, now with a = 0. The same NAND receiver
sends 1, so the next write changes P.

The two inputs can be set independently. The gate accepts the
five cells c, 1, a, a, 0 followed by anything. For a given function
and continuation, its entire prepared tape is the same in all
four cases. A preceding write can provide every such pair. Choose
the two operands a and NOT c and forward the fresh result after
a low incoming address.

## The common schedule

Use the east-moving frame R(t,j) = row(t,j+t). These are the
times and moving indices for a short program with one binary
decision and one subsequent write. Bit 0 is a spare at the far
west of the tape.

| Tick | Start index | Event |
| ---: | ---: | --- |
| 0 | 385 | First command |
| 64 | 257 | First seven-cell output, beginning c, 1, a, a, 0 |
| 120 | 129 | Sixteen program cells beside the arriving ten-cell front |
| 128 | 129 | First of four common two-cell boundary readings |
| 132 | 129 | New command f(c,a), 1 |
| 196 | 1 | Two records following the conditional write |

The first and last writes each take 64 ticks. The gate takes
68 ticks. A longer delay may add an arbitrary multiple of 64
ticks to any of those stages. All functions take the same time
and space with a given choice of delays. For example, using
table bit 2c+a to encode f(c,a), NAND has table 7 and XOR has
table 6.

## How a receiver works

For the last eight ticks of travel the leading ten cells take
one of six values. The proof uses the two input bits to restrict
which values can occur. Each function has a fixed 16-cell word
that meets the incoming front at this point. Evolve these 26
cells for eight ticks to obtain ten output cells. Their first
two entries follow the same four-tick trace for all four inputs,
for a given function. On the next tick they read f(c,a), 1.

The common trace is what allows another computation to follow.
The passive inverse prepares the unused tape for those four ticks
using one representative trace, then prepares the preceding
receiver without consulting its inputs. On the actual row the
entire unused tape reaches the intended state in all cases.

[The compiler](../../../Rule30/CouplerStripeSelectGateProgram.lean)
allows any finite sequence of ordinary writes, [delayed returns](RETURN.md)
and these binary decisions. There is still one outgoing address.
Each decision uses a new prepared receiver. This does not give
arbitrary access to the older outputs or an unlimited supply of
operands.

## Verification

[Receiver words](../../../Rule30/CouplerStripeSelectGateLogic.lean)
and the [common boundary](../../../Rule30/CouplerStripeSelectGateWall.lean)
are checked by kernel reduction. The [arrival](../../../Rule30/CouplerStripeSelectGateApproach.lean)
and [physical operation](../../../Rule30/CouplerStripeSelectGateMeet.lean)
hold for unbounded allowed gaps. The theorem
[decideNext](../../../Rule30/CouplerStripeSelectGateWire.lean)
connects the two actual sender sites to the next changes of P
and Q. [Independent inlet and realization](../../../Rule30/CouplerStripeSelectGatePins.lean)
give all four input pairs.

```sh
make orbit_fast
python3 -m research.coupler.stripe_select.coupler_stripe_select_gate
python3 -m unittest tests.python.coupler.test_coupler_stripe_select_gate
lake build Rule30.CouplerStripeSelectGatePins
```

The native test replays all 64 combinations of four live pairs
and sixteen functions from an initial address through the final
write. The scalar replay separately checks each common boundary
and the independence of the prepared receiver from its inputs.
