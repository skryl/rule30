# One generated bit controls a heartbeat and growing eight-rule readings

Two literal inputs at sites 4 and 6 suffice. On the second tick the
cell at site 4 equals their AND. It has two consequences on the same
ordinary orbit.

* A stationary listener sees `00` at sites −1 and 0 for the first time
  at tick 8 on inputs 00, 01 and 10. On input 11 site 0 gives
  `1110` forever and the pair never appears.
* On 11, at scheduled dates, whole records of the eight-rule program
  with payload `0101` recur in growing numbers. The same readout on
  the three other inputs gives only zeros. **In a separate copy**,
  clearing the generated high at site 4 on tick 2 causes the alarm
  and clears every one of those record readings, however late.

The [joint theorem](../../../Rule30/TrackBeaconGrowthResult.lean)
identifies the source outcomes and later configurations. This alarm
reports the initial branch decision. It does not wait for a physically
executed queue to empty. The observation supplies the date and number
of records. Doubling the number of repeated pairs does not give that
many independently writable symbols.

## Reproduce the comparison

```sh
lake build Rule30.TrackBeaconGrowthResult
python3 -m research track_beacon_growth 11
python3 -m research track_beacon_growth 11 --cut
python3 -m research track_beacon_growth 10 --round 6
python3 -m unittest tests.python.track.test_track_beacon_growth
```

The [replay](track_beacon_growth.py) computes ordinary light cones
for the early alarm. It uses the proved prefix recurrence to skip to
the later samples and a separate bit-by-bit queue interpreter for
comparison. The [tests](../../../tests/python/track/test_track_beacon_growth.py)
also run forward through short prefixes to check the recurrence.

## A fixed listener

At sites 0, −1, −2, … repeat `1011111`. Put the low 13 bits of
`1797 + 8a + 32b`, low bit first, at sites 1 through 13. All sites
farther east are zero. Both periodic exteriors are common to all inputs.

| Input ab | Tick 2, site 4 | Site 0, ticks 0 through 8 | First 00 | First empty source round |
| --- | --- | --- | --- | --- |
| 00 | 0 | 111011100 | 8 | 3 |
| 01 | 0 | 111011100 | 8 | 5 |
| 10 | 0 | 111011100 | 8 | 7 |
| 11 | 1 | 111011101 | never | never |

The [clock proof](../../../Rule30/TrackBeaconGrowth.lean) follows all
possible 13-bit eastern prefixes of the live branch, allowing either
next bit at each step. The four sets have 36, 36, 40 and 37 members.
Each forces the next western column and returns a member of the next
set. This proves perpetual silence even if the material beyond site
13 is arbitrary. It also explains why this particular protected
listener cannot later receive a halt generated entirely in that region.

## Two readings per source round

Use the [eight-rule table](../spool/README.md) at cursor 4 with
initial letters `0a0b`. Each round has a generation of X records
followed by one of Y records. For 11, each pair 01 creates two new
pairs. At the start of round k there are N = 2^(k+1) pairs.

The [site map](../../../Rule30/TrackBeaconGrowthTape.lean) reads ray
i at physical site 13 + t − i. Every record has its own ordered set
of raw cells. Each bit position j starts at 48 + 14j. For X, use
offsets 9 and 12 at the padding and high positions, respectively.
For Y, use 7 and 11. The same mask is used on every input. Read X at
tick 2^(64 + 672N) − 2 and Y at 2^(64 + 1344N) − 3. The next X is
one tick after Y. The [ray proof](../../../Rule30/TrackBeaconGrowthRays.lean)
reduces the dates to four and five inverse scans from tick two. It
checks the finite prefix and a period-14 continuation.

The all-zero bank denotes the empty tape. A separate cell gives the
cursor half. These readings match the source at every generation on
11, and on **all four inputs from round 7 onward**. The restriction
matters. On 10 the source still has a letter at round 6 while the
raw bank is already zero. The agreement after exhaustion gives no
simulation of the intervening finite program. Neither the comparison
nor the diagnostic edit is part of the physical listener.
