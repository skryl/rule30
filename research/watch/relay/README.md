# A live register repeatedly selects countdown speeds

One Rule 30 orbit can run any finite list of NAND stages, each with its own
initial count. Every stage uses the **actual register from the previous stage**
as a speed selector. A final return carries the result to site 2, where a
program can use it or test it. The 01 detector at sites 0 and 1 runs on every
tick, including before the return.

```sh
python3 -m research watch_relay 5,1 6,1 9,1 --and 10 1 1 --ops '1?'
python3 -m research watch_relay 5,1 6,1 9,1 --and 10 1 1 --ops '1?' --change 2
```

The first command builds a finite patch on the period-155 left wall and zero
right tail. An initial AND uses the two literal ones. At tick 27 the AND is
a physical cell at site 10083. Its count reaches zero at tick 360. The read
at tick 390 is already an operand of another speed choice.

| Start | Register site | Register | Command | Initial blocks | Cut tick | Blocks left | Result tick | Result |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 390 | 9942 | 1 | 1 | 5 | 570 | 2 | 600 | 0 |
| 600 | 9862 | 0 | 1 | 6 | 816 | 0 | 846 | 1 |
| 846 | 9767 | 1 | 1 | 9 | 1170 | 4 | 1200 | 0 |

The zero reaches site 2 at tick 25290. A NAND with one writes one, then
the conditional test produces the first 01 at tick 25391. The second command
changes only site 9767 at tick 846 in a diagnostic copy. The count then
empties by tick 1170 and the same receiver reads one. The detector remains
silent forever. The diagnostic plays no role in compiling the normal run.

## Stage geometry

Write `d,m` for a depth at least five and a Boolean command. At a stage
start let the register be at site `x+2`. The complement of the command is
at `x`. Let `y = x - (15d+5)`. From `y+1` to `x-5` are d copies of the
15-cell block 16332 in low-bit-first order.

At +36d ticks the count starting at `y+1` is zero if NAND is one, and at
least two if NAND is zero. Sites `y+3` and `y+5` hold AND and NAND. At
+36d+30 the complete register invariant holds at `y+2` with the NAND
value. This determines the next speed choice, including when the next
depth differs. These statements hold for arbitrary bits beyond the
allowed input prefix. An optional initial AND uses depth at least seven.

A one-cell diagnostic works for every true command with an incoming one.
Changing the one to zero introduces a different fast marker. It also
empties the count and makes the receiver return one. If every subsequent
command is one, the two answers remain opposite through the whole suffix
and a bare test distinguishes them by first report versus eternal silence.

## Why the detector sees no earlier report

A separate backward lemma applies to any Rule 30 orbit. Suppose the row
at tick T contains d copies of the twelve-cell block 1992 at sites
1 through 12d. If `8T+21 ≤ 12d`, then sites 0 and 1 have never shown 01
at a tick strictly before T. For T divisible by three, `8T+5 ≤ 12d`
suffices. Nine known cells force a predecessor pair independently of the
unknown cells further right. Repeated inversion recovers a growing left
section of the safe period-twelve wall at earlier ticks.

The compiler arranges this prefix at the end of all moving stages.
With T their total duration, choose `D = 2 ceil(T/3)+2` and put the last
moving register at site `12D+3`. The physical twelve-cell return then
takes `30D+30` more ticks. It delivers the same bit to site 2 for the
stationary accumulator. If an instruction or final probe reports after
i successful stationary updates, its first hit is at
`T+30D+30+100i+1`. Otherwise the trajectory enters the silent invariant.

## Construction and proof map

`watch_relay.patch` returns the first coordinate and the entire finite
patch in increasing site order. Outside the patch, extend leftward by
`watch_program.WALL` and to the right by zeros. The left rail depends on
the programs and depths alone. Choosing the literal AND depth with
`aligned_prime` fixes the absolute phase of the left wall across programs.
Replay compiles just the needed left cone and iterates ordinary Rule 30.

Import `Rule30.WatchRelayAligned`. The following names are under
`Rule30.Watched.Control` and its namespace `Fifteen.Relay`.

* `Twelve.Guard.landing`, `buffered` and `shield` prove backward silence
  and the stationary register return.
* `Stage.finish`, `execute`, `registers` and `Prime.registers` locate the
  physical inputs and outputs on a single run.
* `schedule` and `Prime.schedule` give the exact first report or
  permanent silence. `programmed` and `Prime.programmed` prove the encodings.
  `Prime.aligned` fixes the absolute phase.
* `Flip.count`, `Flip.decisive` and `Prime.decisive` prove the intervention
  result and its effect on the bare test.

The number of stages, their depths and the command bits are encoded in
advance. The live bit controls the countdown and following write, while
the next stage still arrives at a scheduled time. This construction lacks
an unbounded, data-dependent program loop.
