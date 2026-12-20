# One address bit per site

A single finite Rule 30 row accepts an unsigned binary address. Each
input has one site. The same row, with just those bits set, emits a
pulse train followed by a delimiter. A receiver can use the length to
read a programmed bit or to end a countdown.

The encoder accepts **any number of inputs**. The certified lookup
programs cover three inputs, plus any four-input program with a valid
certificate. A native search covers the full four-input family.
Increasing the address width still costs exponentially many cells.
An unbounded reusable memory would require further work.

## Try a lookup

```sh
python -m research.general.lookup.weighted --mask 0x96 --address 5
python -m research.general.lookup.weighted --exhaustive
python -m unittest tests.python.general.test_lookup_weighted
```

Mask 0x96 is odd parity. With address 5 the low three bits are 1, 0
and 1. Five clock pulses cross the port, then the receiver produces
zero. The output uses the same space-time coordinate for every mask
and address. To check this, the exhaustive replay supplies a fresh
ordinary finite row to the native orbit runner for each of the 2,048
cases. It asks for **one bit**, with no address-dependent tap, edits
or external decoding of the pulse train.

| Address width | Input sites, low bit first | Tick and ray of handoff | Full patch | Final tick | Output site |
| --- | --- | --- | --- | --- | --- |
| 3 | −363, −1049, −1887 | 2236 and 3420 | −4213 through 0 | 2816 | −1397 |
| 4 | −363, −1049, −1887, −3029 | 3364 and 5170 | −7253 through 0 | 4842 | −2411 |

Every cell outside the patch starts low. The separate
[table encoder](../../bobbin/logic_return/Boundary.md) changes a
program field independent of the address. For the three-input case
the 340 westernmost cells suffice to change programs. The replay
tests that layout on every program. Table entries use a joint code.
The [alternative selector](SELECTOR.md) supplies an individually
writable cell per table entry for all arities by replicating the
address bits.

## Why the address is available in the orbit

In the moving frame, ray n is physical site t − n at tick t. Read
the pair on rays n−1 and n−2 with 00, 01, 10 or 11 encoded as 0, 1,
2 or 2 respectively. Write Q for the twelve trits 200212201220 and F
for the 26 trits 20020201222121222012201220.

For nonnegative weights w and literal bits a, put S = ∑wᵢ and
N = ∑wᵢaᵢ. Let k be the number of weights. The following dimensions
are [theorems](../../../Rule30/SelectorWeightedBinary.lean).

```text
input j      −363 − 534j − 152 times the sum of all earlier weights
ray n         754 + 534k + 152S
tick t        484 + 360k + 96S
trace at n    Q repeated N times, then F
receiver      the prescribed data on rays starting at n at tick t
```

Each lane resets its carry, loads a literal once, then complements it.
The next wᵢ fixed slots all use that carry. A low adds eight pulses per
slot and a high adds nine. The [common prefix](../../../Rule30/SelectorWeighted.lean)
therefore has a known length, independent of the inputs. A final
recoding stage exposes just the variable count. For a receiver that
changes under the common clock, the compiler computes its preimage
using the known prefix alone. The clock pulses after the handoff can
then interact with the actual receiver.

Choosing weights 1, 2, 4 and so on gives N equal to the address and
S = 2ᵏ − 1. The [wiring proof](../../../Rule30/SelectorWeightedPhysical.lean)
fixes every other cell regardless of the valuation. The
[finite clipping proof](../../../Rule30/SelectorWeightedFinite.lean)
preserves every retained ray for all time.

## Reading and timing

* [Three inputs](../../../Rule30/SelectorWeightedQuery.lean). Lean
  verifies all 256 encoded tables with one fixed site and tick. Each
  possible count delays the onset of the same receiver response by
  twelve ticks per unit. Eight different samples of that response
  provide the eight answers.
* [Four inputs](../../../Rule30/SelectorWeightedWide.lean). Lean
  proves the implication from a valid certificate to a raw result and
  checks odd parity, with code 57783200. An exhaustive native search
  and separate mask replay cover all 65,536 programs at the receiver.
  Those are distinct levels of verification.
* [Stationary timer](../../../Rule30/SelectorWeightedTimer.lean).
  Prepend a flag b and scale all weights by 28. The receiver sees
  28N + b pulses. One physical site reads high for the first N samples
  and then reads the complement of b. Samples are 984 ticks apart.
  The row length depends only on the weights, including a finite
  receiver long enough for the maximum N. A low flag gives an extra
  high at the endpoint. No claim is made about its later samples.

A timer can wait a long time on the strength of a short binary input.
The finite stock and the regular sampling schedule matter here. A
proof of universality would need a computation that supplies further
data on its own and a local detector valid for every tick, including
nonhalting runs.
