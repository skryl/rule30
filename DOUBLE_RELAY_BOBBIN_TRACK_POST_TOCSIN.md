# Repeated fixed-site reports with a live choice of gap

One Rule 30 orbit sends a bit from site 166 to a receiver at −884
and returns it to site 166. It repeats forever. At each visit an
instruction may hold the bit for any number of turns, then keep or
toggle it. The receiver sees only the column at −884. It uses the
same procedure after every visit, including after either kind of
instruction. It needs no list of dates, wait counts or bit values.

The live bit selects between two raw highs separated by
`34244 + 17982 w` ticks, where `w` is the current wait count. Each
round has **exactly one high in the two slots**. Other ticks of the
same column can also be high. A fixed finite-state receiver identifies
the slots. It buffers a fixed number of bits and counts fixed intervals,
without counting how many waits have occurred.

## One round

A visit begins with `0110b` at sites 162 through 166. The west side
contains orders independent of `b`. The east side beyond the five bits
is unrestricted. The next visit begins at the same location after
`250848 + 17982 w` ticks with `0110(b XOR invert)`.

| Relative tick | Raw observation at −884 |
| ---: | --- |
| 143241 | First completed failure of the [Cue](DOUBLE_RELAY_BOBBIN_TRACK_POST_CUE.md) drift check |
| 165389 | First reply slot, reading `b` |
| `198294 + 17982 j` | Low for `0 ≤ j < w`, then high at `j = w` |
| `199633 + 17982 w` | Second reply slot, reading `!b` |

The receiver can start scanning anywhere from tick 0 through 14521.
For each candidate start `s` it checks

```
column[s+64361] = column[s] XOR (column[s+64360] OR column[s+128720]).
```

Let `c` be the completion time of the first failed check. Observe the
first reply at `c+22148`. Beginning at `c+55053`, test every 17982
ticks until the first high. Call this time `j`. Observe the second
reply at `j+1339`. Restart the drift check at `j+52554`. A high can be
reported as soon as it is read in either slot.

Two Courier hops and three Apex turns of size 4 bring `b` to phases
14 and 15 respectively at tick 180310. Turn 15 preserves both phases.
After `w` holding turns, use the following equal-duration instructions.
The final turn lands 162 sites east of an ordinary return.

| Operation | Turns | Phase pairs after each turn, ordered by `b = 0, 1` |
| --- | --- | --- |
| KEEP | 6, 1, 3, 15 | (5,6), (12,9), (7,15), (2,15) |
| TOGGLE | 6, 2, 3, 14 | (5,6), (13,10), (1,12), (15,2) |

The shared first turn generates phase 5 exactly on low input. Phase 5
alone raises the sensor 2115 ticks after that turn. The reset marker
distinguishes the second tick of a holding turn from tick 776 after
turn 6. Thus a high at the first slot and a high at the second slot
are both consequences of the same local gate, observed on the same
column.

## Physical timing and causality

On a TOGGLE visit, the interval between consecutive accepted highs is

| Gate at this visit | Interval to next accepted high |
| --- | ---: |
| 0 | 216604 |
| 1 | `285092 + 17982 (w + w')` |

Here `w'` belongs to the next visit. At **any** reached visit, flipping
only site 166 exchanges these two cases. It also flips every subsequent
gate and decoded bit. The launch calendar stays unchanged. The switch
moves a physical high between two different ticks within each visit.

For any sequence `f` of natural numbers, alternate zero waits with
`f(n)` waits, toggling every time. The raw high intervals then come in
pairs of lengths 216604 and `285092 + 17982 f(n)`. The initial bit
chooses the order within every pair. With `f(n)=n`, a fixed short gap
is followed by arbitrarily long gaps on a single orbit.

**Scope.** Any ultimately periodic order stream, including any finite
prefix followed by a loop, has a finite encoding with common periodic
tails for the two inputs. The proof uses return of the entire western
half-row. For unrestricted `f`, the construction installs the wait
sequence on a generally nonperiodic western half-row. The growing
example uses that freedom. The local gate controls reply timing and
the value fed back to the next visit. The wait counts and update
instructions are supplied in advance. No computation of unbounded
wait counts from a finite tag program is claimed.

## Proof and replay

Lean files share the prefix `Rule30/DoubleRelayBobbinTrackPostTocsin`
and namespace `Rule30.DoubleRelay.Bobbin.Track.Post.Tocsin`.

* `Return`, `Pause`, `Circuit` give the return, end marker and physical visit.
* `Support`, `Contact`, `Loop` give the western construction, inherited
  Cue detector, and arbitrary repeated execution.
* `raw` in file `Reader` identifies each decoded
  reply with site 166. `Edit` proves `only` and `correction`.
* `Period` gives `finitePlan`, `common` and `fixed`.
* `Pulse` and `Gap` prove `pair`, `ring`, `hit`, `highAt`, `live`,
  `spacing` and `alternating`. The accepted events `Hit` are defined
  using the ordinary column only.
* `Agenda` proves `pulseTrain`, `programmed`, `unbounded` and
  `finiteAgenda`.

```sh
make orbit_fast preload_fast
python3 -B double_relay_bobbin_track_post_tocsin.py
python3 -B -m unittest discover -s tests -p test_double_relay_bobbin_track_post_tocsin.py
```

The example samples every tick at −884 plus each five-cell port on one
finite cone. With waits 0 and 2, TOGGLE then KEEP, a zero input fires at
199633 and 416237. Flipping just the returned bit at tick 250848 moves
the second high to 486445. Flipping the initial bit instead gives
165389 and 486445. In all three runs the next two physical gates arrive
at 250848 and 537660.
