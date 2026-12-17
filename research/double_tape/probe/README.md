# A recurring branch on live eastern cells

One command repeats every 404 ticks at a fixed site. Each visit samples an
actual Rule 30 cell and uses it to choose the next trit. The incoming lower
tape is the same for both outcomes and both initial inputs. Its left tail
is ultimately periodic. The right tail can be blank.

The construction is in `Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe`.
The underlying trit and the period-101 marker are described in
[DOUBLE_TAPE_THREE.md](../three/README.md).

## The exact feedback rule

Use trit 1 for an open visit and trit 2 for a reset visit. At tick
$404i$, site 7 holds the Boolean $b_i$ which is false in trit 1.
Let $a_i,c_i,d_i$ denote sites 11, 12, 13 at tick $404i+9$. Then

```text
b_(i+1) = site 11 at tick 404i+11
        = (not b_i) and a_i and (c_i or d_i).
```

The input window therefore opens at least once every two visits.
`Here.recur`, `Here.opening` and `Here.advance` hold for every turn.
`Here.periodic` proves eventual periodicity of the initial left exterior.
The two trit detectors both use sites −406 through 7. By `Here.detect` a
detector fires precisely on the 404-tick visits with its trit value.
In particular, `Here.fires` shows that, starting open, the trit-2 detector
fires exactly 393 ticks after each true sample, with no intervening hits.

The incoming word has integer value 456879, least significant bit first at
sites −21 through −3. The earlier 385 sites of the card are aligned stock.
When the trit is 1, the delayed four-bit part of its interface at tick 9
fixes the last two concealed rays before the sample. The two-tick update
exposes the live AND/OR formula. The lower word through ray −1 is common
at tick 11. Depending on ray 0, a rightward marker appears on ray −119
at tick 93 or ray −81 at tick 62. Trit 2 forces the first case. Both
paths restore the whole prescribed lower half at tick 404. The proof
uses prefix certificates for these short collisions and the general
rightward lane theorem for the remaining travel.

## Two independent exterior sites

The initial rows `relay p u` agree outside sites 10 and 211, and are
blank above site 211. The 211 site lies outside the first sample's
light cone. It reaches the very same sensor on later turns.
`relay.sample`, `relay.decision` and `relay.exact` give the following
truth table on one uninterrupted orbit.

| Sample tick | Alarm tick | Trit-2 detector |
| ---: | ---: | --- |
| 11 | 404 | p |
| 415 | 808 | ¬p ∧ ¬u |
| 819 | 1212 | ¬p ∧ u |
| 1223 | 1616 | p ∧ u |

All later turns continue to obey the feedback rule. The four observed
functions require no assumptions about later sensor values. The initial
patch of the two inputs is separate from the optional intervention
`Here.force`. At any open visit, setting sites 11 through 22 to zero and
writing a bit at site 10 selects that bit on the next visit, with the
same subsequent command supply. The two settings differ only at site 10.

## Replay

```sh
lake build Rule30.DoubleTapeProbeRelay
python3 -m unittest discover -s tests -p test_double_tape_probe.py
python3 -m research double_tape_probe 0 0 --turns 19
```

The Python program builds the needed finite prefix of the constant tape,
runs the entire light cone and checks both windows at every tick. For the
displayed inputs the states are `11211121211211111121`, with trit-2
alarms at 808, 2424, 3232, 4444 and 7272. The command supply does not read
the two inputs or any predicted trace.

This gives physical feedback and a second remote data input on one orbit.
Whether a family of remote inputs can implement unbounded counter updates
while preserving the stationary controller remains open.
