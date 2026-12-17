# Finite Apex programs on one period-101 background

Every finite list of [Apex commands](../../../Rule30/TagRelayApexCommand.lean)
fits between the same two periodic tails. All sixteen initial phases
share the same western patch. The register returns to site 0 after
every command, and a final read reports the state reached after the
last command. The [Selvedge](../../forward_loom/selvedge/README.md) stock then
resumes permanently through site −884.

A command can be a stationary return with extra spins or an entire
program on the Holly Four register which brings its result back to
Apex. The theorem uses only the command interface, so it also covers
other finite combinations with certified return and support.

## The two tails

Initially the west agrees with the following function at absolute
site j beyond the finite patch. The east is zero from site 38.

    stock(j) = (863665196630573900275863889223 >> ((111 + j) mod 101)) & 1

Let T be the sum of the command durations. The patch has at most
**25T + 636,554 sites**, including 38 register sites. Its width
and western part are independent of the initial register. The
[encoding](../../../Rule30/TagRelayApexSelvedgeCode.lean) uses the same literal
101-bit list indexed outwards even when T varies.

The [stream comparison](../../../Rule30/TagRelayApexSelvedgeStream.lean) also
applies to a finite prefix of any infinite Apex program. It gives
every intermediate physical phase and the last one. Initial sites
from −T eastward agree with the infinite program. Thus any cell with
j − t ≥ −T agrees at tick t, including the sensor through T − 884
when T is large enough.

## Why the last reader moves east

A regular Apex launch can add a high at site −884 on phase 5. Ending
with another such launch at the same place would allow an extra
report. The final reader launches at the usual place and lands one
site farther east. From its landing onward a fixed release sequence
isolates the sensor from all sixteen possible packets.

The [last reader](../../../Rule30/TagRelayApexSelvedge.lean) uses the following
quantities, computed from T alone.

| Quantity | Value |
| --- | --- |
| Extra spins c | 27(T + 12) mod 101 |
| Receiver distance | 1292 + 7c |
| Landing tick U | T + 16702 + 86c |
| Stock resumes at S | U + 662 |
| General western margin | 3966 + 25U |

At time U, site 1 starts a new register. Site −884 reads the adjacent
column of the open launcher during the next 662 ticks. Its only
possible extra high would be at −883, beyond the sensor. At every
absolute time t ≥ S and every j ≤ −884, the raw Rule 30 value equals
`stock(j + 10t)` from the formula above.

The [stock proof](../../../Rule30/TagRelayApexSelvedgeStock.lean) shows
U ≡ 25 and S ≡ 81 modulo 101. This aligns the western field with the
original absolute phase. Backward synchronization yields the general
margin. The executable can shorten it after checking 2U consecutive
cells of overlap with the same stock. It trims by a multiple chosen
to preserve the same outward list.

## Replay

```sh
make orbit_fast preload_fast
python3 -m research tag_relay_apex_selvedge 11 0
python3 -m research tag_relay_apex_selvedge 5 0
python3 -m unittest discover -s tests -p 'test_tag_relay_apex_selvedge.py'
lake build Rule30.TagRelayApexSelvedgeCode Rule30.TagRelayApexSelvedgeStream
```

The first argument gives the initial phase. The remaining integers
give the successive spin counts. With one zero-spin command, phase 11
returns as 5 and the final high occurs at 18807. Phase 5 instead
returns as 11 and the initial high occurs at 2115. The two continuous
columns differ only at those ticks in the replay. Both land at
37092 and resume stock at 37754.

The Python interface also accepts a tuple of Holly Four scripts as
one command. For example, `replay((("F",),), 5)` applies a noninjective
map. Custom `Command` values supply the cost, western preparation and
state transition. The simulator checks the stationary phases, the
last landing and the complete terminal column on a single cone. The
phase samples in this executable use known visit times. The stock
theorem itself does not assert an unclocked detector for arbitrary
commands. The program is finite and the stationary register has
sixteen states.

The Lean namespace is `Rule30.TagRelay.Apex.Selvedge`. The main
results are `Installed.final`, `Installed.steady`, `Installed.west`,
`physical`, `Installed.prefixTurn`, `Installed.read` and `cone`.
