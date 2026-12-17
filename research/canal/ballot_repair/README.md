# Reusing a generated pair of cyclic-tag ports

A single Rule 30 installation supplies two editable cells on **every**
round of an infinite trajectory. A change to either cell stops the
computation. A change to both restores the entire interface for the
next round. Earlier rounds can contain any mixture of double changes
and ordinary operation.

## Ordinary trajectories

Use the cyclic tag table `(0,1,01)` on `p11`. Start on the usual
phase-11 Canal medium at station `d`. Put `p` at `d+52` and a fixed
high at `d+54`, both normally low. All sites east of `d+469` are
unrestricted. Every step is ordinary Rule 30.

| Input | Commands 8, 9, 10, 11 | Subsequent commands |
| --- | --- | --- |
| 011 | 1, 01, 1, 1 | 01, 1, 1 repeated forever |
| 111 | 01, 1, 0, ε | stopped |

The first eight tapes use the ten cells at `d+50…d+59`, one
command per tick beginning at zero. Command 8 uses three cells
near `d−114` on tick 579. For round `n ≥ 0` put

```
s = d − 164 − 82n
T = 641 + 258n
```

The same three literal decoders then apply to every round.

| Command | Tick | Sites in that row |
| --- | --- | --- |
| 9+3n | T | Include s+25 if s+26 is low, then include s+24 |
| 10+3n | T+20 | The sole symbol is at s+19 |
| 11+3n | T+96 | Include s+2 if s+1 is high, otherwise read ε |

The occupancy and payload cells at `s+26` and `s+19` are generated
by the evolution. On the infinite branch they read 0 and 1. Changing
the first cell changes the second, after 20 ordinary steps.

## Counterfactuals on the 011 trajectory

Flip the first cell, the second cell, both, or neither at the listed
ticks. No other cell is changed. In the table each row records the
tapes after the selected changes at that round.

| Flips | Phase 0 | Phase 1 | Phase 2 | Subsequent behavior |
| --- | --- | --- | --- | --- |
| 00 | 01 | 1 | 1 | full inlet returns |
| 10 | 1 | 0 | ε | permanent western lock |
| 01 | 01 | 0 | ε | permanent western lock |
| 11 | 1 | 1 | 1 | full inlet returns |

For either single change command `11+3n` is the first empty tape.
The first possible contact at `s` vanishes, as does every later
contact at `s−41k` for every nonnegative `k`. Both matched cases
produce a pulse at `T+96` and regenerate **the same 88 bits** at
`s−82+1…s−82+88` at `T+258`. Thus no upper bound on the number of
matched rounds is needed in the proof.

The ordinary and double-change histories differ at the pulse.
Their 56-cell prefixes at `s+1` are respectively `0x6f26a341940adb`
and `0x576ee0aed40adb`, low bit first. Their common 16-bit pulse
alone only certifies contact. To prove reuse, adjoin 82 ordinary
western cells to each 56-bit prefix and propagate the resulting
138-cell interval for another 162 ticks. Both force the same
`0xc4e0996f6eb69fd4de719c` at the next inlet. All these finite
projections allow a fresh arbitrary bit on every eastern update.

## A stationary acknowledgment

Take `d=533m` with positive `m`. The ordinary 011 trajectory gives
first `01` at sites 0 and 1 at tick `221+1677m`. The first vertical
`1001` at site −3 ends at `229+1677m`. The ordinary 111 trajectory
keeps that column silent forever.

For the 011 diagnostics, allow `n` matched rounds before the tested
round and require `4+2n ≤ 13m`. This locates the test east of or at
the fixed receiver. Either matched outcome still gives the first
`1001` at the same tick. Either single flip silences it permanently.
**The stationary signal acknowledges continued processing.** An
empty tape can be read directly on the moving schedule. Observing
an absent acknowledgment as a finite decision requires a deadline.

## Checks and limits

Build `lake build Rule30.CanalBallotRepairClock`. In namespace
`Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Repair`,

* `simulation` covers both ordinary inputs with the same increasing
  schedule, including every tape on the continuing branch.
* `Ready.repeat` and `Seed.round` prove the reusable inlet and the
  three tape values for any prior matched history.
* `Seed.live` and `Seed.cause` give both raw single-cell interventions
  at arbitrary rounds of one orbit. `Seed.empty`, `Seed.arrival` and
  `Seed.silent` cover arbitrary prefixes of matched diagnostics.
* `acknowledgment` and `receiver` prove the stationary signal and its
  all-time quiet control.

```sh
python -m research canal_ballot_repair 0 --prefix 101 --switches 11
python -m research canal_ballot_repair 0 --prefix 0000 --switches 01
python -m research canal_ballot_repair 1
python -m unittest discover -s tests -p test_canal_ballot_repair.py
```

A prefix bit 1 schedules a pair of flips, while 0 leaves that round
alone. The replay executes the logical tape updates separately and
checks the first stationary signal by scanning all ticks in a finite
cone. The Lean proofs extend beyond that horizon. The dates and sites
of diagnostic interventions are external. Unbounded reuse here applies
to one fixed table and a bounded tape family. A mechanism for feeding
arbitrarily many fresh symbols from a growing live queue is still needed.
