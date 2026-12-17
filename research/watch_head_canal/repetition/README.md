# A three-cell code that repairs one wrong bit

[Try a damaged copy](https://rule30.computer/#circuits?demo=growth&mode=repetition&word=101&t=389) · [Compare a damaged quiet word](https://rule30.computer/#circuits?demo=growth&mode=repetition&word=001&t=389)

Encode **send** as `111` and **quiet** as `000`. Change any one of
the three cells, or leave them alone. The ordinary Rule 30 evolution
produces the same answer. Even the first packet time is unchanged.

The receiver compares **one fixed site with itself 13 ticks earlier**.
Rule 30 performs the majority operation before the signal reaches the
receiver. The three input cells can be arbitrarily far away.

| Three data sites in increasing order | At the sender | At site 0, two links away |
| --- | --- | --- |
| 000, 001, 010, 100 | Permanently silent by tick 217 | Every high arrives forever |
| 111, 110, 101, 011 | Identical 16-cell packet at tick 130 | First 01 at 388, first missing high at 389 |

## What the protection covers

The [receiver theorem](../../../Rule30/WatchHeadCanalRepetitionClock.lean)
covers any number n of [Canal links](../overview/README.md).
The sender station is at d = 41n. Put the three data cells at
d+44, d+45 and d+46. All other initial cells can be identical for
the eight cases. On a send, the complete packet `0x0adb` reappears
at every station d−41j for the first time at tick **130 + 129j**.
Its one-column clock misses a high exactly one tick later.
On quiet, the corresponding clock never breaks.

[Transmission](../../../Rule30/WatchHeadCanalRepetitionTransmission.lean)
also allows arbitrary new values at **every site strictly east of
d+228 on every tick**, including tick zero. This is an extra stress
test. The unedited orbit needs no intervention at all. An ordinary
receiver may simply watch the pair 01 or compare a single cell
13 ticks apart. It needs no initial phase, distance or deadline.

This corrects one error in the three data cells at the instant the
transmitter is presented. Two wrong copies reverse the decision.
The proof assumes an intact clock medium and the prescribed frame
through d+228. It gives no general immunity to later faults inside
the device. The code converts a local message into a reliable
physical packet. A universal machine would still have to generate
that message from a running computation.

## Exact layout

1. Through d use the period-533 Canal background in phase 11.
2. At d+1 through d+41 place the low bits first of `0x63e6e22f16`
   in 41 cells. The leading high-order zeroes count.
3. At d+42 through d+57 place the 16 bits of `0x9861`, replacing
   bits 2, 3 and 4 with the three data bits. All ones gives `0x987d`.
4. Supply zeroes through d+228. A blank eastern exterior works.

The [kernel check](../../../Rule30/WatchHeadCanalRepetition.lean) evolves
all eight layouts until the pulse or a closed silent set appears.
The silent set is closed under both possible incoming bits on each
subsequent step. The transmission proof uses the finite dependency
cone to preserve each step, then the 129-tick regeneration theorem
at every later station.

## Reproduce

```sh
make repetition_search orbit_fast
./repetition_search auto
./repetition_search scalar
python -m research watch_head_canal_repetition --links 2 --tail 011101
python -m unittest discover -s tests -p test_watch_head_canal_repetition.py -v
lake build Rule30.WatchHeadCanalRepetitionClock
```

The [searcher](../../../native/repetition_search.cpp) evaluates 512 candidate rows
at a time with AVX-512, 256 with AVX2 or 64 with scalar words. Among
65,536 headers with this approach, protocol, clock phase, positive
polarity, required launch tick and lock test, it finds one contiguous
three-cell repetition code. This uniqueness is a search result only.
