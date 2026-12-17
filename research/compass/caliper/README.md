# Following the left edge with one retained position

Two heads can read every [Siren](../siren/README.md) input on an
unmodified Rule 30 trajectory. **Only one position has to persist
between ticks**, in addition to the fixed program and finite control.
It belongs to a head traveling on or outside the expanding left edge.
An upper probe always returns to its starting ray before the next
tick. The same lower head stores the gap used to read a symbol and
the station used to time a write.

The reader is external. It can make arbitrarily long horizontal walks
on the current row. It tests when the heads meet and when the upper
probe reaches a fixed ray. It starts with the lower head at or to
the left of the patch. These capabilities still exceed a fixed local
halt detector. No autonomous Rule 30 circuit for the heads or proof
of weak universality follows.

## Read an actual symbol

Use the original Queue header on the Siren input. It gives the
finite table before the first strobe. Strobes are $P$ ordinary
ticks apart, with $P=16\cdot 2^{\max(1,d)}$ for header width $d$.
At tick $t$ a ray $i$ is site $t+i$. The upper probe starts on
the one at ray $-2$. Use a fixed right-moving reference on this
ray for the horizontal walks below.

Find the leftmost one by moving the lower head right from its
initial position. Between scans follow that edge left one site
per tick, keeping any offset already stored.

1. Move the upper probe left one cell at a time until it first
   reads one. On each such step the lower head moves right one
   cell unless it already reads one. Set a bit if the lower head
   ever has to stay.
2. Reverse the two heads together. Stop when the upper probe reaches
   the next one. The scan has returned it to the starting ray.

If the lower head started $D$ places behind the edge and the top
gap was $g$, its new offset is $\max(D,g)$. The bit tests $g>D$.
The first scan at strobe one just sets the initial offset. Thereafter
read the bit on every strobe until the first strict increase. Count
strobes modulo seven only, restarting this count on each increase.

| First residue | Second residue | Read |
| --- | --- | --- |
| 1 | No second search | One |
| 2 | 1 | Zero |
| 2 | 4 | Empty |

For a zero or an empty appendant, start the next read in place.
Stop on an empty tape. A one with nonempty appendant selects a
positive even body value $B$ from the header and starts a write.
The slot advances cyclically after each completed command.

## Find the next write contact

Return the lower head to the first one and move it one cell left.
Its offset from the left edge is now one. Perform the following
round, initially at rate two.

1. Move both probes inward until the lower probe reaches its first
   one. Ignore coincidences on this leg.
2. Move the upper probe right until it reaches ray $-2$. After each
   of its steps take the specified number of lower steps to the left.
   Remember any coincidence at the start of this leg or after any
   unit move on it.

Repeat at rate two until the first round with a coincidence. Then
take one round at rate $B/2$, ignoring coincidences. Leave the lower
head on its present ray. Advance **one ordinary tick at a time** with
this head moving one site right per tick. At the first one the left
edge has caught it. Run a fresh gap scan on this row, then resume
the reads.

For the proof let $W$ be the distance from the leftmost one to ray
$-2$. A rate-$b$ round starting with offset $n$ ends with offset $bn$.
The two probes meet during the return exactly if $n\ge W$. Thus the
last doubling starts with the least power of two $N$ reaching $W$.

At command $j$ with survivor $w$ let $K=8^{j+1+|w|}$. In Queue
coordinates the surviving opening has stream index
$s=8^{j+1}(\operatorname{body}(w)+2)$. A one can never be the sole
symbol since every nonempty compiled tape ends in zero. Thus $w$
is nonempty. Its leading octal digit is at least four and its body
is even, so $K/2<s\le K$. The left-edge law gives

$$W=2Ps,\qquad PK<W\le 2PK,\qquad N=2PK.$$

The last doubling ends with offset $2N$. The final round produces
offset $BN$. The closing speed is two, so the first contact is exactly
$BPK$ ticks later. This is the opening of the surviving tape with
the appendant added. The heads never calculate $W$, $s$, $K$ or $N$.

## What the edges tell us

The write time uses the moving edge and the finite program entry.
The **read** uses ones inside the patch. A report means two successive
positive main reads. The first report comes from a generated pair.
Reports recur arbitrarily late if and only if the source reaches a
marked one. An empty tape never gives a report.

At every report the last successful gap scan passes a specific zero
strictly between the two scan origins. On an otherwise identical
comparison row, replacing that zero by one changes the same scan
from positive to negative. Both extreme edges, the whole header,
and the entire exterior are unchanged. The comparison is a diagnostic.
All actual reads and writes run without intervention.

This is dependence of the specified scanner on internal data. It
does not exclude an alternative reader that computes the answer
using exact edge coordinates. In fact the Queue width encodes the
whole phase, as [Span](../span/README.md) shows. The lower head in
this experiment uses only a first-one test, and the stretching
rounds keep a meeting bit rather than the numerical distance.
The [Swing](../swing/README.md) turn counter is gone, at the cost
of the unbounded walks across the row.

## Verification

Import [CompassCaliperContact](../../../Rule30/CompassCaliperContact.lean)
in namespace `Rule30.Rotor.Front.Pair.Compass.Caliper`.

* [Scan](../../../Rule30/CompassCaliperScan.lean), [Record](../../../Rule30/CompassCaliperRecord.lean)
  and [Read](../../../Rule30/CompassCaliperRead.lean) prove the two-head
  comparisons and the exact positive, negative and empty cases.
* [Stretch](../../../Rule30/CompassCaliperStretch.lean), [Scale](../../../Rule30/CompassCaliperScale.lean),
  [Station](../../../Rule30/CompassCaliperStation.lean) and
  [Drift](../../../Rule30/CompassCaliperDrift.lean) prove the meeting,
  first-arrival and append laws.
* [Command](../../../Rule30/CompassCaliperCommand.lean) and
  [Start](../../../Rule30/CompassCaliperStart.lean) give the repeated
  simulation invariant and invariance under left padding.
  [Alarm](../../../Rule30/CompassCaliperAlarm.lean) proves `exact` and
  `recurring`. [Time](../../../Rule30/CompassCaliperTime.lean) and
  [Contact](../../../Rule30/CompassCaliperContact.lean) prove chronology
  and the single-cell comparison on actual reporting rows.

```sh
lake build Rule30.CompassCaliperContact
make orbit_fast
python3 -m unittest discover -s tests -p test_compass_caliper.py
python3 -m research compass_caliper --verify
python3 -m research compass_caliper --long
```

The native replay checks every sampled site against an independent
Rule 30 light cone. A full one-empty-rule Queue reads 1, 0, then
empty from input 10. A separate compact test supplies the rules
11, empty, empty, empty externally on a $P=32$ lower carrier.
It writes 11 after the surviving zero and reads both generated
ones. These are component tests, with 11,312 and 231,137 distinct
samples respectively. The much longer compiled Siren header period
is covered by the general proof.

| Head value on compact carrier | Read tick | Interior threshold ray | Next opening |
| --- | ---: | ---: | ---: |
| 1 | 288 | −24 | 110,880 |
| 0 | 113,440 | −29 | 113,440 |
| 1 | 129,824 | −37 | 129,824 |
| 1 | 260,896 | −43 | 260,896 |

The lower head waits on ray −224,258 during the first write.
The extra `--long` test supplies 0110 to the same lower carrier.
The pair is then recognized at tick 6,290,208 on ray −51. That
test uses the moving-strip recurrence for the upper sites and the
proved left-edge law for the exterior. It does not include the
independent light-cone comparison.
