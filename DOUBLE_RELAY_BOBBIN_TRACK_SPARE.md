# A common receiver for two approaching bits

A literal bit waiting on a right-moving ray meets another bit coming
left. Their generated XOR appears at the physical input site two ticks
before the configured read. In equality mode this XOR controls a
westbound signal. The observer checks for `00000` at fixed site 73 on
every tick. Neither bit occurs in the construction of the western plate.

## Raw installation

Choose nonnegative `m,n`. Set `T=2m+4`, `D=2T−2`, and take the
[Welcome](WATCH_HEAD_CANAL_WELCOME.md) port `J=Solo.Gate.port T n`.
Write `A=J−T`. The western prefix at sites strictly below `A` is
the ordinary Solo installation for a single high at `A` with no
other highs to its east. Compute that prefix once. Use the following
upper half for every choice of four bits.

| Initial site | Value |
|---|---|
| A, A+1, A+2 | 1, 0, b |
| A+3 through A+D−1 | 0 |
| A+D through A+D+2 | u, v, w |
| Above A+D+2 | arbitrary |

Only the four specified cells vary. `Spare.station` gives the following
Boolean function for occurrence of the five zeros.

```text
b = 1     u
b = 0     (not u) and (v or w)
```

Thus `v=w=0` gives AND of `b,u`, and `v=1` gives equality for
either value of `w`. With `u=1` and arbitrary continuation the result
is the stored bit `b`. A negative result leaves the entire observed
column equal to the background forever. On a positive result the
first five zeros start at `Welcome.arrival T n + 43`.

## Why a common plate works

Use offsets from `A+s` at tick `s`. At even ticks through `2m` the
first three cells are `10b`. At odd ticks through `2m+1` they are
`(!b,b,b)`. The first two always have OR one, and the first is
high at even ticks. These two conditions continue through `T−1`
even as the bits meet. They keep every negative offset identical
to the dummy installation through tick `T`. In particular there is
no consultation of a previously computed western preimage for the
selected values.

At `T−2`, the cell at offset two, now physical site `J`, is exactly
`b XOR u`. In the `v=1` mode the result passes through to the same
physical site at `T`. A single flip at `(T−2,J)` toggles the entire
outcome with no change to the receiver. The same one-cell substitution
is possible on any even tick from zero through `T−2` at the moving
offset two. All other cells at that tick are identical between the two
branches. `matched` proves full row equality after this substitution,
and `column` includes the unchanged past station samples.

For `u=1,v=0`, the two choices of `b` give opposite read values at
`J`, a common low at `J+1`, and rightmost difference `J+2`. The
initial aperture bit at `A` is common. The last differing site
at every tick `s` is `A+s+2`. This attains the spare bound of
[Leak.two](DOUBLE_RELAY_BOBBIN_TRACK_LEAK.md) on any common
east-finite continuation. The construction works for general tails
as well.

## Repeated intervention test

Fix `v=1`. At each tick `2i` for `0≤i≤m`, the cells at
`A+2i+2` and `A+D−2i` carry the two current bits. Either, both,
or neither may be toggled there. All other cells remain untouched.
Evolve by the ordinary rule between these diagnostics. The alarm
still tests equality of the final bits at the same time, after any
such sequence. The proof uses a backward witness to invoke the
existing receiver theorem. The experiment only flips the named
sites and continues from that actual row.

For example `m=20,n=0` gives `A=3954,J=3998,T=44`. Start with
`b=u=0,v=1,w=0`.

| Physical flips (tick, site) | First 00000 completion at 73 |
|---|---|
| none | 13422 |
| (8, 3964) | never |
| (8, 3964) and (34, 4006) | 13422 |
| only (42, 3998), after the XOR is formed | never |

On the two positive runs, site 0 is high at all three ticks
13663, 13664 and 13674. The formal `signal` theorem gives both
the first station event and this downstream trip after arbitrary
admissible diagnostic sequences through tick `2m`.

The ordinary gate needs no interventions. Its date is set by the
gap and plate geometry, and it has one release. The optional changes
are external causal tests. They do not supply a spontaneous stream
of writes from a tag queue. The [Race](DOUBLE_RELAY_BOBBIN_TRACK_RACE.md)
comparison instead accepts variable positions without a configured
western appointment.

## Checks

```sh
lake build Rule30.DoubleRelayBobbinTrackQuietSpareSignal
make orbit_fast
python double_relay_bobbin_track_spare.py
python -m unittest discover -s tests -p test_double_relay_bobbin_track_spare.py
```

Lean namespace `Rule30.DoubleRelay.Bobbin.Track.Quiet.Spare`.
The key results are `Slot.station`, `station`, `control`, `equal`,
`sharp`, `spare_bit`, `matched`, `toggles`, `Live.wait`, `Live.edit`,
`Live.reflect`, `replay` and `signal`. Python probes both moving sites,
the generated bit, the port, station and downstream samples on one
trajectory for each test. The Lean proof supplies the infinite-time
negative guarantee.
