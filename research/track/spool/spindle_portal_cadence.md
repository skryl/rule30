# Repeated gate writes and a growing carry register

A 45-cell patch on a blank west and period-31 east executes an
alternating NAND/OR program forever. The target **c** that it writes
at tick 3 is physically present at tick 15 and affects the outcome
of the next command. A separate fourth bit **d** can also respond.
Every eight commands those two outputs can launch a scan into a
growing carry register on the same Rule 30 line.

This is a fixed instruction cycle. There are four independently
initialized data cells. The unbounded region has a binary carry
schedule, with no proof of arbitrary memory addressing or of
branching back from that region to the instruction cycle.

## Replay

```sh
python -m research.track.spool.spindle_portal_cadence --state 0111 --ranks 5
python -m research.track.spool.spindle_portal_cadence --state 0111 --flip 0
python -m research.track.spool.spindle_portal_cadence --state 0111 --program '1?1111111'
python -m unittest tests.python.track.test_track_spool_spindle_portal_cadence
```

The first two use one infinite wallpaper and the last replay uses
eight generated pulses with blank exteriors. Build `orbit_fast`
to use AVX acceleration when supported. The simulator in
[spindle_portal_cadence.py](spindle_portal_cadence.py) samples
literal windows of the ordinary forward run. The edit is an
optional diagnostic on a copy after observing the selected output.

In the first example ray z at tick t is the physical site `t+z`.
The operand bits a, b, c, d occupy rays −3, −4, −5, −6. The mode
is ray +1. The gate XORs its result into c.

| Tick | Gate | Input abcd | c at +3 | Next abcd at +15 |
|---:|---|---|---:|---|
| 0 | NAND | 0111 | 0 | 1100 |
| 15 | OR | 1100 | 1 | 1110 |
| 30 | NAND | 1110 | 1 | 0011 |
| 45 | OR | 0011 | 1 | 0110 |
| 60 | NAND | 0110 | 0 | 1101 |
| 75 | OR | 1101 | 1 | 1111 |
| 90 | NAND | 1111 | 1 | 0010 |
| 105 | OR | 0010 | 1 | 0111 |

The four cells repeat after at most eight commands. Changing just
c at age 3 changes its value at the following command and the
output at age 18. At age 30 the independent d cell differs exactly
when a and b differed at the initial visit. These statements apply
at every visit with two available commands, and are proved in
[CadenceCause](../../../Rule30/TrackSpoolSpindlePortalCadenceCause.lean).

## How the two programs alternate

The [38-bit header](../../../Rule30/TrackSpoolSpindlePortalCadence.lean)
is `0x123eb851e0` for NAND or `0x2c601851e0` for OR. Its least
significant bit is at site 38, with bits of increasing index to the
west. The next three sites 0, −1 and −2 are `0,1,1`. The eastern
half-line from site 39 repeats the 31 bits of `0x3c74543`, low
bit first. The western half-line below −6 is arbitrary for the
gate statements.

Every 15 ticks the [wall](../../../Rule30/TrackSpoolSpindlePortalCadenceWall.lean)
returns and the header turns into the other header. With M=1
selecting OR, the command implements

```text
a' = a XOR (NOT M)
b' = b XOR a XOR M
c' = c XOR (if M then a OR b else NAND(a,b))
d' = d XOR ((NOT b) XOR ((a XOR b) AND c))    for OR
d' = d XOR NOT ((NOT b) AND (a XOR c))        for NAND
```

A full [Restart](spindle_portal.md) script can supply the same
fifteen-tick blocks. Its generated count C supports C complete
instructions. The [finite theorem](../../../Rule30/TrackSpoolSpindlePortalCadenceBoard.lean)
requires no input-dependent command reload. A one-cell pin can
change the timer without changing the initial program or register
preparation. The eight-pulse example uses 6,495 explicit starting
cells. Its visits begin at tick 4,459. Later ticks beyond the
supplied count have no certified instruction semantics. The infinite
and finite supplies use different initializers.

## What happens beyond the fourth bit

Use the infinite version, start in NAND mode with `c=d=1`, and
leave the region below −6 blank. At each 120-tick return both
generated bits c and d are high. Together with the neighboring
operands they produce `NOR(a,b)` one tick later at ray −5.
Changing the previous generated OR result changes this signal
([gateCause](../../../Rule30/TrackSpoolSpindlePortalCadenceCarry.lean)).

The distance D from the head at −6 to rank j increases strictly
with j and lies between j and `240·2^j`, exclusively. The rank
is reached at return `2^j·m`, with old bit `m mod 2`. The usual
[HeadContact](../../../Rule30/WatchHeadCarry.lean) crossing writes
a complemented bit that is read at the next visit. For 0111, the
first five distances are 1, 3, 6, 7 and 9.

The pulse also uses the empty interval ahead of the carry.
Write `D=2d+1` or `D=2d` and let p denote the emitted NOR cell.

* For odd D, at age d+2 the rank itself contains
  `old XOR p XOR ((d+1) mod 2)`.
* For even D, at age d+1 the rank still displays its old value.
  One tick later the next western cell is XORed with
  `old OR (p XOR (d mod 2))`.

A single edit of the emitted p affects the odd write in every case
and the even write exactly when the stored digit is zero.
[CadenceMemory](../../../Rule30/TrackSpoolSpindlePortalCadenceMemory.lean)
proves the return and unbounded scan. [CadenceCarry](../../../Rule30/TrackSpoolSpindlePortalCadenceCarry.lean)
proves these signal paths. The script that lists distances is an
external measurement. No stationary halt alarm or universal
simulation follows from these moving-ray results.

## Repeated use of a generated write

Let z be the written ray, at distance D for odd D and D+1
for even D. At every even visit the gap from the head down to z
is empty, allowing the same head to test that location. A high
bit stops the scan. A low bit lets it advance at least one more
site. This is the local carry scan, not a halt of a tag program.

The immediately adjacent western ray z−1 also acts on that
bit. At each rank j above zero, z−1 toggles at every odd visit
and holds at every fourth visit. Both happen infinitely often
on the original orbit. An isolated diagnostic change to the
completed write exchanges stop and advance, and toggle and hold,
at **every even visit at least two visits later**. Toggle compares
the neighboring bit before and after one tick in each run. That
neighbor need not have the same starting value in both runs.
The experiment does not reset the register or keep changing it.
The proof uses persistence of the difference on a moving ray,
which allows intermediate changes in the stored value.

[CadencePass](../../../Rule30/TrackSpoolSpindlePortalCadencePass.lean),
[CadenceReuse](../../../Rule30/TrackSpoolSpindlePortalCadenceReuse.lean) and
[CadenceSwitch](../../../Rule30/TrackSpoolSpindlePortalCadenceSwitch.lean)
prove these properties for every rank. Run
`reuse(0, 1, 2, 1, 4)` and `reuse(0, 1, 2, 1, 4, flip=True)` from
the Python module to compare the two physical updates. The
ordinary schedule is still a particular counter orbit. This
does not supply independently programmable commands at each rank.
