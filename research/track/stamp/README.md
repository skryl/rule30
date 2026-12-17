# What a generated Queue date already contains

Give a reader the elapsed strobe count to one genuine octal Queue
probe, after all original input cells have been consumed. From this
one integer the reader recovers the **entire initial raw input, command
number, and current raw tape**. It does not need the cyclic table, the
initial size or the sampled value. This theorem concerns the original
probe date. Repeated copies obey more limited rules below.

Consequently [Sync](../sync/README.md) cannot give two different input words
the same appointment and the same clock stride. On that construction the
stride and common tick alone recover every input bit. At width N it uses
at least 2^(N−2) distinct strides. This restriction applies to the octal
Queue clock and its particular probes. A receiver that accepts
variable dates is still possible.

## How to read the date

Write x for the initial tape, k for the number of completed commands
and v for the nonempty current tape. For a word w, B(w) reads its
digits in base eight, with 4 for low and 6 for high, first digit least
significant. The physical probe on rank 3k + 1 occurs 8^k strobes
after launch. Retries on the same ray come every 4·8^k strobes. With
retry number m, the elapsed count d obeys

```text
B(x) + 1 + d = 8^k · (B(v) + 2 + 4m)
```

Take m = 0. Read d in base eight from the least significant end.
Each digit 1 means an initial high, and 3 means an initial low.
These digits encode x because k is at least its length. The next
digit must be 5 or 7, so no tape size is needed.

Restore B(x)+1 to d. Remove factors of eight until the quotient
is no longer divisible by eight. If its low digit is 6, the current
head is low. The number of removed factors is k. Subtract 6 from
the quotient and divide by eight to get the residual tape body.
Otherwise the quotient is odd. The current head is high, the number
removed is k+1, and subtracting one gives the residual tape body.

[Decode](../../../Rule30/TrackStampDecode.lean), [Strip](../../../Rule30/TrackStampStrip.lean)
and [Probe](../../../Rule30/TrackStampProbe.lean) prove the arithmetic. [Raw](../../../Rule30/TrackStampRaw.lean)
checks that every retry carries the same real moving cell.
[Result](../../../Rule30/TrackStampResult.lean) recovers the full Track input
from appointment and period. The related [binary-clock result](../../queue_veto/fuse_stamp/README.md)
uses different digits and a different argument.

## What survives repeated probes

| Allowed retry numbers m | Guaranteed recovery |
| --- | --- |
| Any, once k exceeds the original length | Initial word |
| Even, including the first generated command | Initial word |
| Multiples of 4 | Also k and current head |
| Multiples of 16·8^r where r counts the bits after the head | Also the entire current tape |

There are [exact collisions](../../../Rule30/TrackStampCollision.lean). On the
single-rule table appending `1`, the input `1` at k=1 on retry 13 and
the input `10` at k=2 on its first probe both have d=473. The original
probes both read the same head. On the same table and input `1`, the
command at k=1 on retry 14 and the next command’s first probe after
generation both have d=505. Changing the single appendant from `10`
to `11` gives a collision of different generated tails at d=441 when
the first table uses retry 4.

Even [opposite outcomes on the same Track table](../../../Rule30/TrackStampBoundary.lean)
can collide at the first generated command. For payload `00100` the
input `0` halts. An odd retry of its first generated probe at k=8
shares its elapsed count with the first generated probe at k=40 on
the immortal input `00100`.

This decoder presumes an authentic sample. Running it on arbitrary
times does not authenticate a command or provide an autonomous alarm.

```sh
lake build Rule30.TrackStampResult
make orbit_fast
python -m research track_stamp
python -m unittest discover -s tests -p test_track_stamp.py
```

The replay uses scalar or AVX Rule 30 on two versions of the small
pair clock for the 473-tick collision. The large Track examples use raw
source replay and exact integer timing.
