# What fits between two Canal clocks?

Suppose two sites 41 cells apart follow the ordinary
[Canal rhythm](../overview/README.md). The western site leads by one
tick. Can we hide one independent queue bit in the 40 cells between
them while both clocks stay on time?

**No, once the clocks have run long enough.** This result requires
only two single-column traces. The cells between them and on either
side start unrestricted. Even the two-site test for a packet is
absent from the assumptions.

[Play a quiet link](https://rule30.computer/#circuits?demo=growth&mode=qreturn&word=1%2F0&t=65)
or [watch a packet disturb it](https://rule30.computer/#circuits?demo=growth&mode=qreturn&word=1&t=1297).

## The statement

Write C(t) for bit `t mod 13` of `0x13d6`, numbering bits from
zero at the low end. Watch site b and site b−41 at every tick
from 0 through T. Suppose the readings are C(t+p) and C(t+p+1)
for a common starting phase p.

* With p = 0 and T ≥ 65 the entire link agrees with the
  ordinary background at every tick from 12 through T.
* For any p and T ≥ 77 the same guarantee holds from tick 24
  through T. Waiting up to twelve ticks aligns the eastern clock.
* This applies simultaneously to every link in a strip of
  arbitrary length. Two runs with those station traces agree
  throughout every link over that interval. The adjacent pair
  at b and b+1 cannot read 01 between ticks 24 and T−1.

The result applies to these spacings, phases and uninterrupted
clocks. A different clock, a deliberate interruption or data
beyond the last station can still work. The existing
[return packet](../study_return/README.md) breaks the rhythm.

## Why the clocks determine the hidden cells

Whenever b is high, its western neighbor is forced. Rule 30
uses the complement of that neighbor as the next value of b.
That leaves only 16 unknown readings of b−1 in the first 40
ticks, one for each low of b. Try all 65,536 possibilities.

Knowing two columns gives the column immediately west by the
identity

```
left(t) = center(t+1) XOR (center(t) OR right(t))
```

Repeat the identity to reconstruct all 40 interior cells at tick
zero. Evolve that row forward with the observed endpoints. At every
high of b, reject any candidate whose neighbor gives the wrong
next value. This allows extra candidates because we ignore any
further constraints on the eastern exterior.

Ten candidates survive. They already agree on all 40 cells at
tick 12. With identical endpoints, ordinary forward evolution
preserves agreement. This proves uniqueness of the interior under
the stated assumptions. It does not assert that every surviving
candidate extends to a genuine orbit.

## Reproduce

The [table](../../../Rule30/WatchHeadCanalBetweenTable.lean) uses a bit
of a large integer for each candidate. The Lean kernel checks the
calculation. [Seed](../../../Rule30/WatchHeadCanalBetweenSeed.lean),
[Sweep](../../../Rule30/WatchHeadCanalBetweenSweep.lean) and
[Rows](../../../Rule30/WatchHeadCanalBetweenRows.lean) prove that every
possible orbit with these endpoints has a covered candidate.
[Result](../../../Rule30/WatchHeadCanalBetweenResult.lean) proves the
finite-time claim and its extension to an arbitrary strip.

```sh
lake build Rule30.WatchHeadCanalBetweenResult
make orbit_fast
python -m research watch_head_canal_between
python -m unittest discover -s tests -p test_watch_head_canal_between.py -v
```
