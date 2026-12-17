# Bell through a blank interval

A variant of [Bell](../overview/README.md) puts an instruction's marked-one
signal on a pair of adjacent cells. Both sites stay fixed during a read.
One can also choose a minimum slot number. At genuine launches the pair
then accepts a marked one exactly when its slot reaches that threshold.

The pair receives a **clock return**. Other returns occur between
instructions, and the pair must move to receive later launches. This
leaves the continuously armed halt test open.

## Physical layout

Use zeros on the left, the nine bits `110100011` from site zero in
increasing order, and the 143-cell HeadPilot background starting at
offset `(9 + 110·96 − 7) mod 143` on the right. In the moving frame
ray i is physical site i+t at tick t. All rays from 9 up follow
HeadPilot with a 96-tick advance.

At age A let a return of depth d mean d zeros immediately below ray 0
and a one at ray 0. Let n be the integer part of d/2. Observe sites
A−n−1 and A−n for n ticks beginning at A.

* They must both read zero throughout.
* At A+n the right receiver must read one.
* For odd d also require the left receiver to read zero at A+n.

This is an exact test of the return. For **any** Rule 30 row the first
n quiet ticks of the two sites are equivalent to an initial gap of 2n
zeros centered between them. After those n ticks, the sites display
the two original outside bits. The proof grows the interval one pair
at a time. Consequently everything below ray −d may be replaced
arbitrarily at preparation without changing this test.

## Which returns count?

With d = 12 the return occurs precisely at multiples of 416. The Lean
proof checks the first 416 updates and proves that the half-line
starting at ray −12 resets. On adding one more zero to the required
gap, the return period either stays put or doubles. Each new moving
ray is an XOR accumulator driven by the previous two. On a return of
those two, its net change is a fixed bit. Thus two periods suffice,
and an odd multiple of one period cannot restore a changed bit.

Every period 416·2ᵏ is attained. At a positive return age A the leading
one at ray −2A forbids a gap of length 2A. A fixed period cannot survive
arbitrarily many extensions, and doublings cannot skip any k. Some
small examples from the replay are

| d | Return period |
| --- | ---: |
| 12 | 416 |
| 13–14 | 832 |
| 15–16 | 1,664 |
| 17–19 | 3,328 |
| 20 | 6,656 |
| 21–23 | 13,312 |
| 24 | 26,624 |

The shifted code `Bell.Port` keeps the six-bit Bell digits. At the
end of a tape in slot h it uses a terminal of 2 for odd h or 22 for
even h, plus 26 times a payload z. For a launch in slot j the physical
age is

```
A = 32 · 64ʲ · (body + 1).
```

The final factor is odd. Divisibility by 13 is equivalent to the
program being at its marked phase with a leading one. The original
NOR at moving ray 9 still computes that same conjunction at tick A+2.
Hence a depth of period 416·2ᵏ detects exactly a marked one with
k ≤ 6j. Choose k = 6m to test j ≥ m. Every width between 12 and 12+9j
also works at slot j with no extra condition.

For a direct example, use appendants `1`, empty, empty, empty and
mark phase 1. Starting with one bit `1`, instruction zero appends
the bit consumed at instruction one. With z = 0 the two launch ages
are 5,344 and 3,008,512. On the board prepared at the first launch,
sites 3,003,157 and 3,003,158 are quiet for ten ticks from elapsed
time 3,003,168, then the right site reads one. These are ordinary
Rule 30 updates with no external changes.

## Why a fixed pair does not suffice here

For this layout and a marked one, the possible depths depend only on
j. They are exactly those having a return at age C = 416·64ʲ. Thus
the receiver distance n is strictly less than C. The digit bounds
give A ≥ 13C. If the initial board has seed age s and a successful
read starts after t ticks, the right receiver i = t−n satisfies

```
12t < s + 13i.
```

No fixed i can keep receiving such launches at arbitrarily late
times, even if the gap length is chosen separately each time. This
bound concerns the blank passage from the unmodified master seed.
A different transport mechanism could behave differently.

Even on the moving observation line, every fixed width has arbitrarily
late returns. For the empty initial tape in the four-phase example,
no marked command ever executes. Yet sites 89 and 90 receive a depth
12 return at elapsed time 96. A true local halt signal must also
exclude those off-schedule contacts.

## Verification

```sh
lake build Rule30.CompassBellBridge
python3 -m unittest discover -s tests -p test_compass_bell_bridge.py
python3 -m research compass_bell_bridge
python3 -m research compass_bell_bridge --full
```

The default replay uses representatives modulo the proved return
periods. The last command checks the two launch observations and the
off-schedule example from the literal seed, including a full
3,008,512-tick evolution before the ten-tick read.
