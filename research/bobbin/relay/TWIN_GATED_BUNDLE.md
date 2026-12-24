# A conditional debit that keeps both counts

[Two physical registers](TWIN_GATED_DOUBLE.md) established a transfer from
the rear count to the marker of the front count. Here **the same cut that
contains the modified front also contains the full rear**. The front is ready
for another command on the same orbit.

## One operation

Let `b = [j ≠ 0]`, where `j` is the rear count. At the input, the front has
`B + i` pulses. The displacement `B` can be chosen uniformly over a square of
operands. The 407-ray transfer writes the bit `b` into the front marker and
adds 19 pulses. One 713-ray speed record adds `34 − b`. Consuming `B + 53`
periods of 15 ticks leaves `i − b`, provided `b ≤ i`.

The key change is in the finite initial patch. Two more 3,493-ray return
records strengthen the guaranteed rear marker from 22 to 65 to 130 trits.
They increase the front displacement by 378 with the low front selector.
After the transfer and speed record, the rear includes `j` pulses, a known
padding of `B + 53 + (13 if j = 0 else 17)` pulses and a short terminal.
The terminal starts with the first 13 or 4 trits of the same period and
then departs from it.

For `0 ≤ i,j ≤ N`, use the [same parameter formulas](TWIN_GATED_DOUBLE.md)
as before with `B = 15498N + 445`. The finite patch is prepared once. The
unused western commands are common to all inputs, with a periodic exterior
for every eventually periodic command stream. The eastern exterior is zero.
A following `00` command restores the front marker to one and returns
`i − b` another 1,365 ticks later.

## Shared physical reads

On the shifted row, sample site `t − 712` at tick `t`.

* At `808 + 15B`, zero means exactly `i = 0` and `j ≠ 0`. Subsequent count
  claims assume the debit is legal.
* Starting at `823 + 15B`, the samples every 15 ticks are high until the
  first low at index `i − b`.
* The rear can also be read by forward samples. Put `D = 9406 + 293200N`.
  Index zero uses tick `2^D − 181`. Positive indices `r` use
  `2^(D + 15r) − (232 + 15r)`. The first high is at index `j`.

Those last dates are exponential. The executable measures the rear by
inverse sweeps of the physical row at tick `823 + 15B`. It never runs to
those exponential dates. The proof connects the two readings using the
finite-prefix return law. No observer modifies any cell.

A smaller pair uses `B = 598, i = 1, j ∈ {0,1}`. Both runs give high at
tick 9,778, site 9,066. The next sample at tick 9,793, site 9,081 gives
high exactly for `j = 0`. The `00` continuation rereads the modified front
at tick 11,158 and later pulse dates.

## Verification and limit

The [finite checker](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundle.lean)
carries a set of possible four-trit continuations of the known prefix.
A newly forced trit is admitted only when every possibility agrees.
The proof covers all unrestricted continuations. The intermediate masks
of long records are checked in Lean by kernel reduction. Whole-pulse
stability lifts the finite checks to arbitrary counts.

The [shared-schedule theorem](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleShared.lean)
and [replay](bobbin_relay_rail_twin_gated_bundle.py) can be checked with

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleShared
python3 -m unittest -v tests.python.bobbin.test_bobbin_relay_rail_twin_gated_bundle
```

This proves joint retention through one conditional subtraction. A later
front instruction can consume the result. An indefinitely reusable return
to the same two-register interface, with a fresh independent operation on
the rear, remains open.
