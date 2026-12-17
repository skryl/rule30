# How much of a program is in one cell?

[Wire](../wire/README.md) installs one program bit p and two
data bits ab. Appendant zero writes the single letter p on a one.
The other two appendants are empty. The probe at absolute sites
0 and 1 looks for `01` on every tick. It reports precisely when a
generated one reaches phase two. The verification covers eight
ordinary inputs and any number of additional 41-site relay stations.

## A verdict before the generated mark

Write q = 601,705 + 41n. At tick zero the variable sites are q+37,
q+33 and q+27. Seven ordinary Rule 30 ticks later, read these sites
relative to the same q.

| Offset | 23 | 36 | 39 | 40 | 44 |
| --- | --- | --- | --- | --- | --- |
| Bit | b | a | p AND a | p XOR a | p |

[Wire.field and Wire.early](../../../Rule30/WatchHeadCanalWireSteer.lean)
show that the bit at q+39 is already the verdict. On `110` it is
high at tick seven. The marked child only arrives at tick 3,272.
The early probe needs the date. The physical detector works with
no externally supplied time. A correct alarm on these inputs
alone cannot show that the detector can handle an arbitrary
sequence of new commands.

## Three ways to change the program

The first column below is the preparation. In a diagnostic run a
change at tick seven takes effect **after** sampling that tick.
Times in the table are absolute, from installation with n = 0.
Add 129n to each finite time for a longer relay.

| pab | Ordinary | Change p initially | Change q+44 at tick 7 | Exchange the field at tick 7 |
| --- | ---: | ---: | ---: | ---: |
| 000 | never | never | never | never |
| 001 | never | never | 1,912,350 | never |
| 010 | never | 1,912,038 | 1,912,038 | 1,912,038 |
| 011 | never | 1,912,025 | 1,912,025 | 1,912,025 |
| 100 | never | never | never | never |
| 101 | never | never | 1,912,246 | never |
| 110 | 1,912,038 | never | never | never |
| 111 | 1,912,025 | never | never | never |

At the read, toggling the single raw program cell works on both
inputs starting with one. The same change on tape `01` causes a
report under either program. [Wire.rawChange and Wire.stray](../../../Rule30/WatchHeadCanalWireTruth.lean)
prove this for the stationary pair, using
[the four additional traces](../../../Rule30/WatchHeadCanalWireUnused.lean).
Their edited rows start at tick seven, so their local first times
are seven ticks smaller. A single raw change still gives a different
physical row from the other program even where the verdict agrees.

To get the **entire** other row, inspect q+36 at tick seven. Flip
the following sites simultaneously, adding q to every offset.

* On zero, change 37, 38, 40, 41, 43 and 44.
* On one, change 39, 40, 41, 43 and 44.

[Wire.exactChange and Wire.allFuture](../../../Rule30/WatchHeadCanalWireSteer.lean)
give equality everywhere at the change and on every later tick.
The choice depends on data. The same file proves that no fixed
set of flips can accomplish this exchange for both a values. For
example, q+39 has to change exactly when a is one. This is a
diagnosis of the representation. All ordinary runs are unedited.

## Independent full replay

~~~sh
make orbit_fast preload_fast
python3 -m research watch_head_canal_wire_full all --preview
python3 -m research watch_head_canal_wire_full all --scan
for w in 000 001 010 011 100 101 110 111
do
    python3 -m research watch_head_canal_wire_full "$w" --edit exchange --scan
done
~~~

The [runner](watch_head_canal_wire_full.py) reconstructs the shared
western field from a phase-seven wall, the steering plate and one
reference word. The other seven inputs change only the three pins.
The short preview checks the launch cone. Full scans use the
601,745-bit patch and both infinite periodic tails. They compare
the origin on every tick until the first match or the inclusive
horizon 1,912,350 + 129n. The native backend selects AVX-512,
AVX2 or scalar updates.

At n = 0 all 32 scans agreed with the proofs. The `all` command runs
eight ordinary cases, eight single raw changes, two birth changes,
two marked-head changes, two retimings and two retimings with a
second veto. The loop runs eight field exchanges. Absence of a
report through the horizon is a finite check. The lock proofs give
permanent silence.
