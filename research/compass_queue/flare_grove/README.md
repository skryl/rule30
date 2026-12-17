# A whole list of choices after arbitrarily many generations

Grove is a fixed six-instruction cyclic tag program. It rewrites an
entire list of independent flags before it tests any of them. At
each allowed input length there are as many possible dates for the
first mark as there are flags. The all-zero list makes the queue
grow forever. On that input there are infinitely many live misses.

On a corresponding Rule 30 run, watch **1100 at sites 7 through 10**
every tick from zero. The first occurrence coincides with the first
successful test. A second detector, **0011 at sites −2 through 1**,
first reports sixteen ticks later. Both stay silent on the growing
negative case.

| Flag list | Complete rewrites | First marked command | First 1100 | First 0011 |
| --- | ---: | ---: | ---: | ---: |
| `1` | 1 | 23 | 1,740 | 1,756 |
| `10` | 2 | 83 | 7,460 | 7,476 |
| `01` | 2 | 89 | 8,032 | 8,048 |
| `0001` | 3 | 287 | 26,908 | 26,924 |
| `00000001` | 4 | 869 | 82,392 | 82,408 |
| `00000000` | 4 | never | never | never |

**Scope.** The physical installation implements the tests using
[double-spaced Relay](../flare_cut/README.md). Its length
determines the schedule. It exposes the head at each marked phase,
but reconstructing a whole source configuration can require a global
reader. We do not claim a literal Fast Queue at the other phases.
The decision on valid lists is simply whether any flag is one. The
point is to combine depth, independently variable positions, and
causal checks at *every* trial on the same orbit.

## Follow the six instructions

Take a nonempty list of length m = 2^d. Let H = `100`, and let a
flag F(0) be `010000` and F(1) be `001000`. The starting tape
is 2m copies of H followed by the m flags in order, 12m bits in all.
Start in phase zero. Every instruction consumes one symbol. A one
appends the entry shown.

| Phase | Appendant | Role |
| ---: | --- | --- |
| 0 | `100100100` | Grow a pair of H blocks into three |
| 1 | `010000` | Recreate a zero flag |
| 2 | `001000` | Recreate a one flag |
| 3 | empty | Skip |
| 4 | empty | Skip |
| 5 | empty | Report a one before consumption |

The first H of each aligned pair appends HHH. The second starts in
phase three and writes nothing. Each flag starts in phase zero and
appends its exact six-symbol copy. After d+1 full passes the stem
has 3^(d+1) copies of H, an odd count. This time the last H leaves
the flags at phase three. The third cell of each flag now arrives
at phase five. A zero flag is discarded in six commands without
appending. A one flag gives a mark on its third command.

When no flag fires, the remaining stem starts at phase three and
contains at least three H blocks. Every subsequent pair consumes
two blocks, produces three and leaves the new stem in phase three.
Thus the negative run grows by three letters every six commands
without exhausting or marking.

## From a command to a detector

During the complete rewrites the number of six-command groups is

```
sum over j from 0 through d of (2^(d-j) * 3^j + m).
```

Add (3^(d+1)−1)/2 for the last aligned pairs of H. Call the result
N. The first flag reaches its test at command 6N+5, counting from
zero. Flag i reaches command 6(N+i)+5 if all earlier flags were
zero. N uses only d. Neither the first one nor the outcome needs
to be located for installation.

Prepare the N Relay block bits in this order.

1. Copy the first flag.
2. Complement each remaining flag separately.
3. Fill to N with ones and use a final one as the end letter.

Apply the usual double spacing. The left period is 143, the right
tail is zero, and the patch begins at 9 with 1435+3212N cells.
For flag i the absolute address is 9+286(N+i) plus 12 for i = 0
or 13 otherwise. No other initial site depends on that flag.

Command j has physical time

```
572 floor(j/6) + offset[j mod 6]
offset = [0, 4, 8, 12, 16, 24]
```

At every visit to phase five through the first mark, the four sites
are `1101` on a zero and `1100` on a one. The last bit is exactly
the complement of the source head. Every earlier tick is free of
`1100`. In a **separate diagnostic copy** change site 10 just
before sampling. A miss becomes an immediate report followed by
`0011` sixteen ticks later. At a successful trial, changing this
one site silences both alarms forever.

## Verification

```sh
lake build Rule30.CompassQueueFlareGrovePins
make orbit_fast
python -m research compass_queue_flare_grove 00000001
python -m research compass_queue_flare_grove --all 4 --edits
python -m research compass_queue_flare_grove --all 8
python -m unittest discover -s tests -p test_compass_queue_flare_grove.py
```

The replay runs the actual source and scans both physical detector
words continuously to the first hit or a finite horizon. AVX-512
covered all 256 eight-flag lists. The proof handles infinite time
and all depths. Use the namespace
`Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Grove`.

* [generations and shift](../../../Rule30/CompassQueueFlareGroveGenerations.lean)
  prove complete sweeps and the phase change.
  [positive and growth](../../../Rule30/CompassQueueFlareGroveVisit.lean)
  give the two source outcomes.
* [intrinsic, immediate and unique](../../../Rule30/CompassQueueFlareGroveResult.lean)
  prove a positive-duration simulation, local detection and unique
  live source labels on physical rows.
* [literal and change](../../../Rule30/CompassQueueFlareGroveContact.lean)
  cover all trials on all valid inputs.
  [successful](../../../Rule30/CompassQueueFlareGroveWritten.lean) locates
  the marked one among the actual appendants.
* [literalPin and onlyPin](../../../Rule30/CompassQueueFlareGrovePins.lean)
  verify the input addresses and independence.
