# A single changed cell produces an arbitrarily late alarm

Start with the [period-15 background](../seven_edge/README.md).
Repeat `011110111010110` beginning at site 1 in both directions.
Keep testing for the pair **01 at sites 0 and 1 at every tick**.

Choose any n ≥ 0. Site 77+15n initially holds a one. Leave it alone
or replace it by zero. All other sites agree between the two runs.

| Initial value there | Requests | First report |
| --- | --- | --- |
| 1 | A vetoed request every seven ticks forever | Never |
| 0 | 203+10n requests, only the last unvetoed | Tick 1421+70n |

The installation needs one changed cell regardless of distance.
Every request is an actual zero at site 1 at a tick of the form
7j+6, and each veto is a one at site 2 on that tick. At all previous
requests on the positive run, these two cells agree with the
permanently silent run.

The two inputs to the fixed 3,384-phase program are `wire n false`
and `wire n true` passed through `Edge.tape`. Their raw data differs
only at the last bit. The zero case eventually reaches the marked one,
whereas the one case runs on the silent background. The program
generates the intervening data on its own tape. As before, the tag
program implements the particular physical recurrence. The distance
sets the latency and the tag input grows with that distance. This is
a signal transmission result, with no universal computation claim.

## Why one cell suffices

First consider site 77. A kernel calculation follows the first
203 periods of seven ticks, checking a quiet detector throughout.
The 38 positive cells at the return have value `0x3877c657c1`
in low-bit-first order. A light cone of 1459 positive cells suffices
to determine all 38 outputs.

This word is one of 19 possible moving prefixes. Each has the common
low 32 bits `0x77c657c1`. Prepend a 15-cell period and allow every
continuation on the right. Over 70 ticks, the prefix checker tries
both values of the next unknown cell at every step. It can discard
a high bit when its candidate list would exceed 58 words. At the
end it still knows the low 38 bits belong to the same 19-element
set. This proves that the disturbance can cross any additional
number of periods. A separate check on the 32 common bits gives the
veto pattern for the final ten requests. Translation through the
untouched wall supplies every earlier veto.

A diagnostic version waits through j complete cycles on the unchanged
background before toggling that same single cell. It first reports at
tick 7j+1421+70n. This diagnostic changes a running row. The ordinary
two-input result uses only the initial row.

## Replay

```sh
python3 -m research compass_bell_aperture_seven_dot 1000
python3 -m research compass_bell_aperture_seven_dot 1000 --untouched
python3 -m research compass_bell_aperture_seven_dot 20 --after 500
python3 -m unittest discover -s tests -p 'test_compass_bell_aperture_seven_dot.py'
```

The first command samples 10,203 requests with 10,202 vetoes and
finds the first report at tick 71,421. It also checks all 1001 moving
38-bit prefixes. A longer replay with n = 5000 checks 50,203 requests
and reports at tick 351,421. The diagnostic example reports at tick 6321.

Import `Rule30.CompassBellApertureSevenSwitch` and use namespace
`Rule30.Watched.Control.Seven.Edge`. Theorems `single` and `fleetCheck`
certify the two stages. Theorems `trigger`, `literalTrigger` and
`allRequests` give the full ordinary result. Theorem `atReturn`
gives the diagnostic.
