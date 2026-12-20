# An AND gate chooses between two stored bits

Give Rule 30 a request bit Q, two operands X and Y, and two entries
B and C. All five switches are independent. On a request, the cells
generate an address **A = X AND Y** at tick 39. That cell controls
which later entry can change the outcome. If A is zero the result is
B. If A is one the result is C. The fixed alarm fires exactly when
the result is one. Without a request, the record stays in storage
and the alarm remains silent forever.

The [first layout](README.md) accepts a literal address. This second
layout computes it during the run. Each lookup uses one ordinary orbit.

## Read the cells

Choose n ≥ 180, write j = 10n − 32, and use the
[109-cell record](../../../Rule30/HiddenFollowCompute.lean). The
following table lists the only offsets changed when each input
switches from zero to one.

| Input | Offsets from j |
| --- | --- |
| Q | 107 |
| X | 96, 97, 99, 100, 101, 103, 104, 106, 108 |
| Y | 92 |
| B | 18, 19, 21, 22, 23, 25, 26, 28, 30 |
| C | 39, 42, 44, 45, 46 |

For an active request the ordinary cells are as follows.

| Tick | Site | Cell |
| ---: | --- | --- |
| 0 | j + 92 | Y |
| 3 | j + 111 | X |
| 39 | j + 105 | A |
| 41 | j + 87 | C |
| 50 | j + 101 | A again |
| 54 | j + 84 | B |
| 91 | j + 91 | Selected entry |

The first 91 pairs at j + t, j + t + 1 agree on **all 32 inputs**.
This lets the same [receiver](../turn/README.md) accept the output.
Neither operand, the computed address nor either entry enters the
western initialization. The [installation proof](../../../Rule30/HiddenFollowSite.lean)
gives a finite patch from −272n − 882 through 10n + 206 between
periods 2 and 26. The detector watches sites −194 through −2 on
every row, including startup. It fires **once at tick 68n + 171**
on a selected one with Q = 1. There are no other hits at any time.

## Does the address steer the lookup?

The [causal proof](../../../Rule30/HiddenFollowCausal.lean) reverses
the tick-39 cell in a separate copy. On every active input this
reverses the tick-50 cell and selects the **opposite** entry. A
single reversal at tick 50 alone also switches the choice. Both
copies have the same alarm time law with the other entry in effect.
For example, X = Y = 1 with B = 0 and C = 1 gives a hit. Reversing
the generated AND cancels the hit permanently.

The [entry proof](../../../Rule30/HiddenFollowStore.lean) compares
ordinary runs differing only in the original value of C. At tick 41
their entire rows differ in just one cell, j + 87. The corresponding
statement for B holds at tick 54, site j + 84. Reversing one of
those cells changes eventual detection exactly when the generated
tick-39 address selects that cell. These two physical data probes
are both present regardless of which entry is selected.

With Q = 0, at every multiple of 17 ticks the whole half-line
beginning at the record has been translated east by that many
sites. This proves indefinite retention before use. The request
time is still specified at initialization and this lookup accesses
two entries. An indefinitely reusable store whose operations are
requested and updated by the computation remains open.

## Replay

```sh
make hidden_tile_pin orbit_fast
python3 -m research hidden_tile_follow_computed 11 01
python3 -m research hidden_tile_follow_computed 11 01 --flip address
python3 -m research hidden_tile_follow_computed 10 01 --flip copy
python3 -m unittest tests.python.hidden_tile.test_hidden_tile_follow_computed
lake build Rule30.HiddenFollowStore
```

The [replay](hidden_tile_follow_computed.py) checks the fixed detector
through 18 ticks after the possible report. Lean handles the infinite
future. The two commands with a flip are diagnostics on separate runs.

The [continuation theorem](CHAIN.md) follows the tick-91 output into
an infinite sequence of physical read-after-write events and explains
the remaining scheduling problem.
