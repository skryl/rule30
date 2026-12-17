# Separating the eight-phase inputs on Rule 30

The [heartbeat obstruction](../heartbeat/README.md) used a property of the
earlier Queue. On a fixed program all initial rows were taken from a
single master orbit. The [new installation](../../../Rule30/TrackOriginLiteral.lean)
keeps the same eight rules and periodic exteriors but removes that
property.

* Different input tapes can **never** give the same complete Rule 30 row,
  even at different ticks and with arbitrary spatial translations.
* The full [nonerasing interpreter](../../../Rule30/DoubleRelayBobbinTrackLatchScript.lean)
  still works with the [timing-only halt test](../clock_repeat/README.md).
  Arbitrarily late listening attempts of 61 consecutive pulses suffice.
* Only the command reader knows where and when to listen. We have
  **no autonomous stationary alarm**. Distinct orbits permit the search
  for such an alarm. They give no guarantee of distinct local patterns.

## Literal input

For program p and raw binary tape w, put this finite word at site 0
and fill both exteriors with zeros.

```text
1 0 | w | Queue.data(p) | 1
```

The program occupies a fixed number of cells for a fixed interpreter.
Each input bit occupies one additional cell. This installation uses no
prior simulation. The large, unbounded waits now occur inside the
trajectory. The original two-counter compilation can itself produce
very large raw tapes.

## Why the inputs cannot merge

Each nonempty finite row advances its leftmost one by one site to the
west. Immediately behind this new edge, Rule 30 always writes a second
one. A later row therefore begins with `11` while every seed here
begins with `10`.

If two rows agree at times s and t after any translation, cancel
min(s,t) ticks. This is legitimate on finite rows. A rightmost
difference propagates east forever. Unequal dates would make a seed
coincide with a later row, contradicting the two edge bits. At equal
dates the initial left edges align, so the translation is zero. The
rightmost high then fixes the input length. The actual tape cells
give equality of the two inputs.

[Root](../../../Rule30/TrackOriginRoot.lean) proves this for arbitrary finite
seeds starting `10`. [Header](../../../Rule30/TrackOriginHeader.lean) decodes
the immutable input from the returning panel. [Board](../../../Rule30/TrackOriginBoard.lean)
also proves separation when the initial waiting period is moved to
preparation, as in the earlier Queue.

## Tracking a command

Let S be the old panel period, m the raw input length and
S′ = 2^(m+1) S. The new panel holds one extra low followed by the
initial tape before the program. The offset to the prepared board is

```text
A = 1 + S′ (1 + Queue.body(w)).
```

At tick A the moving frame displays the prepared board. The
[one-cell Walker](../../../Rule30/TrackOriginWalk.lean) can reconstruct the panel
from the length and physical header. Its sample at each live command
is the actual binary head. The sample date for command k becomes

```text
D′(k) = A + 2^(m+1) D(k).
```

Here D(k) is the old Walker date. At the new date the physical site is
D′(k) plus the new panel's tap at rank 3k+1. The reader still keeps the
elapsed strobe count and write extent. Both are unbounded.

The [clock proof](../../../Rule30/TrackOriginClock.lean) shows that all
modulo-seven decisions are unchanged for the repeating interpreter.
The offset cancels on subtraction, and doubling permutes both classes
of residues. A [single constant delay](../../../Rule30/TrackOriginMeter.lean)
of 524,287 ticks then places every pulse on a return of the
[stationary meter](../../forward_loom/b75_meter/README.md). Supplying such a pulse
still means clearing one pin from outside the meter. The meter and
the literal Queue are separate experiments.

## Reproduce

```sh
lake build Rule30.TrackOriginMeter
make orbit_fast
python -m research track_origin
python -m unittest discover -s tests -p test_track_origin.py -v
```

The short payload `010` and word `00000` use 899 initial cells.
The fast runner checks actual early rows. The much later command
times are computed by exact integer arithmetic using the proved
clock relation. The first three confirming pulses in this example
are 211, 221 and 261.
