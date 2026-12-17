# A six-bit stationary alarm after two generated decisions

Watch site **6** at every tick, starting at initialization. The first
**101001** occurs exactly when the cyclic tag queue eventually empties.
All six samples of each ordinary report come *after* the first empty
command's physical appointment. One program keeps a growing tape and
the oscillator runs forever.

| First appendant | First empty rank | Empty tick | First 101001 ends |
|---|---:|---:|---:|
| 00 | 3 | 49 | 244 |
| 01 | never | never | never |
| 10 | 4 | 129 | 200 |
| 11 | 5 | 321 | 354 |

[The combined theorem](../../../Rule30/QueueVetoSwellResult.lean) covers these
four programs on the one-symbol input `1`. All nonnegative queue ranks
are available on every board. The moving parser still uses external
coordinates and arithmetic to describe the simulated commands.
The stationary alarm sees only one physical column and receives no
command dates, ranks, intervention flags or termination deadline.

## Source and installation

For program bits `a,b`, use cyclic appendants
`(ab, 0, 1, 11, ε, 11, 11, 11, 11, 11, 11)`. A high head appends
the current word. A low pops without writing. After the initial high
writes `ab`, the next two heads are exactly the two generated bits.
The four tapes after consuming them are respectively `ε, 1, 0, 01`.
Only `1` survives.

[The growth proof](../../../Rule30/QueueVetoSwellGrowth.lean) gives at least
`(n+8)/11` symbols after `n+2` commands on the live run, for all n.
The score is eleven times the number of ones minus eleven times the
number of zeros plus a nonpositive phase adjustment. Each live step
increases it by at least one.

[Install](../../../Rule30/QueueVetoSwellCode.lean) the same Flare bit `135+x`
at every negative site x. Write `010110` at sites 0 through 5.
At 6 through 39 write, low bit first,

```text
0x201872c94 XOR (a * 0x6ccde5e8) XOR (b * 0x28dab208)
```

Set every higher site to zero. Sites 36 and 26 literally hold a and b.
All startup cells are affine in those bits. No XOR of a fixed list
of startup cells, even with a constant, gives the nonlinear halt
answer `a OR NOT b`.

## Why later generated heads matter

The [moving reader](../../../Rule30/QueueVetoSwellClock.lean) starts at tick 1.
It reads a at tick 17, site 53. If a is low it reads b at tick 33,
site 68. If a is high, the extra write moves b's appointment to tick
65, site 100. These are ordinary Rule 30 cells.

The following diagnostics toggle one or both of those generated heads
immediately before reading, on separate copies. The second contact
is [recomputed from the changed first head](../../../Rule30/QueueVetoSwellModified.lean).
The dash means eternal silence. All entries are first report end ticks.

| Program | Neither | B only | A only | Both |
|---|---:|---:|---:|---:|
| 00 | 244 | — | 332 | 332 |
| 01 | — | 420 | 354 | 354 |
| 10 | 200 | 200 | 222 | — |
| 11 | 354 | 354 | — | 200 |

Every diagnostic verdict agrees with [continuing the fixed program
on the altered pair](../../../Rule30/QueueVetoSwellRaw.lean). The two moving
reads are verified on the edited path. The proof of [reporting after
the actual empty visit](../../../Rule30/QueueVetoSwellOrder.lean) concerns the
ordinary runs. No diagnostics occur on those runs.

[The stationary proof](../../../Rule30/QueueVetoSwellTruth.lean) uses
[TideWatch](../../general/tide_watch/README.md). Every positive case follows its exact
22-tick oscillator until the first report. All four quiet cases enter
its protective invariant by tick 216 and never report. The receiver
then tolerates arbitrary eastern activity beyond the protected strip.
This is a limit on the construction. It leaves open a receiver that
can respond to arbitrarily late decisions of general programs.

## Replay

```sh
make orbit_fast
python3 -m research queue_veto_swell
python3 -m unittest discover -s tests -p test_queue_veto_swell.py
lake build Rule30.QueueVetoSwellResult
```

The native replay checks all sixteen traces through tick 600 and
samples the moving reader separately. Lean proves the all-time claims.
