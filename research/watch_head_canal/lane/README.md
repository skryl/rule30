# A second generation returns west

Use appendants 1 and the empty word. Mark a 1 at phase one.
On 10 the first write creates a 1. A phase-one zero passes.
The generated 1 then writes its own child, the first marked head.
On 00 the tape empties without a mark. In both cases the detector
tests **01 at absolute sites 0 and 1 on every ordinary tick**.
Only the positive run ever fires.

For arbitrary nonnegative m and n, put

```
P = 18 + 36864 × 533 × m
T = 3545 P
D = T + 13 + n
b = 41 D
q = b + 13 − T
p = q + 2 T
```

The first alarm on 10 is exactly T + 24 + 129 D. Increasing n
adds western stations. Increasing m lengthens the actual writes
and the return journey. The number of commands stays fixed.

| Positive tape | Command | Tick | Tap | Physical site | Site at m = n = 0 |
| --- | --- | --- | --- | --- | --- |
| 10 | append 1 | 0 | 1 | q + 17 | 2552963 |
| 01 | pass | 385 P | 4 | q + 12 + 385 P | 2559888 |
| 1 | append 1 | 409 P | 7 | q + 7 + 409 P | 2560315 |
| 1 | marked deletion | T | 10 | b + 13 | 2616756 |

At the minimum period the four ticks are 0, 6930, 7362 and
63810. With n = 0 the first alarm is at 8297001.

## Which bit changes

One finite patch runs from site 41 n + 1 through p, between the
533-site Canal wall and a repeating 36-site carrier. For fixed m
and n **only the final cell p changes**. It is 1 on 10 and 0 on
00. The first moving head of the positive run is at q + 17,
a different site. For example, p = 2680566 at m = n = 0.

Starting at q, place 21 bits of 0xedf3e, low bit first. For
i ≥ 21 use bit i modulo 36 of 0x65716a7a3 at q + i, with the
one input substitution at p. On the west, invert Rule 30 once
for the common preparation over T ticks. The terminal field
through b is the phase-zero Canal wall, followed by twelve bits
of 0x800. The inverse uses the two boundary columns of the
unchanged upper word. Either input leaves that field intact
at T. Until T the rows agree through q + t + 1. The first
three positive contact sites in the table are also too far
west to see the input change at their command ticks.

The passive Queue reader has its own launch age on each input.
It reads the same program from both actual orbits. On 00 it
runs two deletions and reaches the empty tape at 27 P. Values
sampled on 00 at the **positive** trial coordinates are a
comparison of spatial histories, not that reader's commands.

## Why the terminal field decides

The carrier has a westbound diagonal of zeros. The input change
travels along it at speed one until it approaches the 21-bit
word. The disturbed twelve-bit front repeats every six ticks
after tick 19. At T the field at b + 1 through b + 24 is
0xa23800 on 10 and 0xa3e800 on 00. The first emits a packet
after 24 ticks. Each 41-site crossing adds 129 ticks. The
second locks within 13 ticks and excludes every future alarm.
Both terminal conclusions allow arbitrary higher cells.

A useful proof shortcut is to pack **time** into each integer.
In the moving frame each cell updates by XOR with the OR of its
two eastern neighbours. Their known temporal columns give a
prefix XOR for the next column west. Shifts by 1, 2, 4 and so on
double the length integrated at each step. The calculation
proposes the 36864-tick history. Lean checks the initial row,
all local equations at once by bit masks, and the return to
the initial word. This avoids a long chain of individual
kernel reductions and also works for the edited words.

## Separate causal checks

* Flip just the positive first head at its command or the
  generated parent at 409 P. Either intervention makes the
  child bit zero and prevents any marked parse at T using
  the same reader. These early edits can disturb the western
  preparation. The parse test alone says nothing about a
  later alarm on those edited rows. For period 18 the separate
  [early intervention proof](../lane_early/README.md) also
  excludes every future alarm, including after changing the newly
  written one at tick 6930.
* Compare the actual first write, which takes 385 P, with a
  hypothetical zero write taking 257 P. Their rightmost
  difference stays on the parent ray. Four ticks before T
  that ray passes b + 16. Replacing its zero there with the
  comparison value 1 removes the marked parse and **prevents
  every future alarm**. This is a one-cell intervention,
  separate from the loaded program. Its terminal field is
  0xa8c800.
* Flipping only the marked child at T gives 0xa22800 and
  likewise prevents every future alarm.

The two installations run autonomously. The general period
and relay length still use a prepared strip for this one
candidate time. This example does not dispatch an unknown
first mark among arbitrarily many commands.

## Check the result

Import `Rule30.WatchHeadCanalLaneResult` and use
`Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane`.
The main theorems are `works`, `launch`, `generated` and
`scale`. See `installed`, `lastCell`, `together`, `moves`,
`deletes`, `passed`, `parentRay` and `lateGate` for the
interfaces. The temporal calculation is in
`WatchHeadCanalLanePlanes` and `WatchHeadCanalLaneTravel`.

Run `python -m research watch_head_canal_lane --ordinary` to replay
the minimum-period cones through T. This reconstructs the
twelve inverse cells needed for those cones. The all-time
claims and the complete lower continuation are proved in Lean.
Use `python -m research watch_head_canal_lane --scale 1 --extra 7`
to check a stretched example by the high-ray period.

See the [complete installation and detector scan](../lane_full/README.md)
for an independent check at minimum period.
