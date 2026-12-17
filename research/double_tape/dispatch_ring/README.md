# A two-counter reply that returns to the same cell

Every sampled event in this construction is at **physical site zero**.
The initial answer arrives immediately after the first temporal word
`0011101110`. If the answer is `q` at tick `r`, the same cell contains

| Tick, for every n ≥ 0 | Value |
| --- | --- |
| `r + 26667 + 53334*n` | q |
| `r + 53334 + 53334*n` | !q |

These readings are the actual B carries of a recurring arithmetic loop,
and each raw B reading equals that operation's modulo-four overflow.
One change to site zero on **either** lane's copy reverses every later
copy at the same site.

Import `Rule30.DoubleTapeDispatchRing`. In the namespace
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch`,
`Counter.timed` gives the result for arbitrary tables and a finite
horizon. `Counter.resolved` takes any proved cutoff. The following two
families report actual halting for arbitrary initial natural numbers.

* `Counter.six` handles every table with **at most six labels**.
* `Counter.paired` allows arbitrarily many labels with at most one
  usable increment of each counter. An increment is usable when
  its successor is a running instruction.

The compiled row has an ultimately periodic left tail and an eventually
zero right tail. The same row supplies all future reports. Between the
specified readings arbitrary bits may occur. This result uses a clock
after the first tag and gives no guarantee of continuous silence.

## Return geometry

The [earlier arithmetic loop](../dispatch_loop/README.md) moves west
after every carry. This variant launches two short guarded geometric
countdowns after each digit. Both countdowns complement the outgoing
bit. Their combined effect returns that bit to the next digit after
a controllable displacement. A brief westward delay sets the exact
position (`Ring.moveBy.send` and `Ring.leg.send`).

The activation uses the last tick of the first tag, `r-1`. Initially
the command is at site +1. A delay of 171 ticks and two countdowns
put that command at site 936 on tick `r+12116`. The two legs then
alternate as follows.

| Leg | Start | Command after release | West delay | Duration | Next start |
| --- | ---: | ---: | ---: | ---: | ---: |
| A | 936 | −103 | 80 | 13340 | 923 |
| B | 923 | −110 | 60 | 13327 | 936 |

Site zero holds the selected carry in inverted encoding **1211 ticks
after each start**. The raw A reading is the complement of the high
bit. The raw B reading is the high bit. The first four copies occur
at offsets 13327, 26667, 39994 and 53334 from `r`.

The low bit comes from the alternating A and B program. The high bit
comes from the previous copied carry. At each leg the high bit debits
a fresh digit initialized to one. The written bit or its complement
drives a physical register. For every leg `i`, `Ring.At.write` proves
that the two-bit count is `(2*q+i) mod 4` and that its next value plus
four times the overflow equals the old value plus one.
`Ring.At.persistent` proves the copy intervention for every pair of
leg numbers `i < k`.

## Faster preparation

`Quick.fill` proves that 83 eight-tick steps suffice to form the
register packet under arbitrary higher material. A one at the right
edge of a known prefix forces its OR with the next cell. At such a
tick only one cell of certainty is lost in the moving frame. Otherwise
two cells are lost. The guaranteed prefix reaches the phase bit after
66 steps for A and 78 for B. Read that bit from the actual row and
continue to the full 305 cells.

## Replay

```sh
lake build Rule30.DoubleTapeDispatchRing
make preload_fast orbit_fast
python3 -B -m unittest discover -s tests -p 'test_double_tape_dispatch*.py' -v
python3 -B -m research double_tape_dispatch_ring 0 --rounds 6
python3 -B -m research double_tape_dispatch_ring 0 --rounds 6 --flip 1
```

The first example replies one at tick 65025. The three B probes at
91692, 118359 and 145026 give `1,0,1`. The second example changes
site zero immediately after sampling the first B probe. Both later
B readings reverse. Python compiles a finite observation cone, runs it
without intermediate reloading, checks every earlier tick of site zero
and checks both geometric returns and their guards.
