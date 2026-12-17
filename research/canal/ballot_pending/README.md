# A generated head with a separately retained zero

The same natural phase-11 Canal field works for eight different words of
the cyclic tag program `(0,1,01)`. Command 19 reads a generated head and
a slot that may hold one more zero. At command 20, the returned head
alone is insufficient to decide which branch continues. Site −3 recognizes
continuation by its first vertical `1001`. It stays on the ordinary clock
forever when the tape empties.

## Initial row and readings

Choose an integer `m ≥ 1` and put `B=533m`. Start with the ordinary
phase-11 field. Flip offsets 3, 4 and 14 from B. Set offsets 1, 2 and 9
to `!p,q,c` respectively. Only those three cells carry data. The
infinite eastern suffix starting at B+531 may be arbitrary.

The logical input, in deletion order, is

```
c !q 0 p q 0 !c 0 0 !p c 0 !c
```

Write `f=!(p && q)` and `w=f && c`. The first thirteen commands consume
all initial symbols. The next six commands process the resulting word.
At tick 53 the head at B−22 equals f. The inverted occupancy bit at B+5
equals !w. When occupied, the payload at B−40 is zero. The tape
therefore reads `[f]` followed by an optional zero. The observed
command-20 decision at tick 64 and B−14 is low exactly when
`f && !w`.

| Input condition | Tape at 19 | Tape at 20 | First empty command | First pulse at B−41 |
|---|---|---|---|---|
| p=q=1 | 0 | ε | 20 | never |
| f=1 and c=1 | 10 | 01 | 23 | never |
| f=1 and c=0 | 1 | 1 | never | 129 |

The ordinary pulse is the exact packet `0x0adb`. Its first arrival
at B−41−41k occurs at tick `129+129k`. For the positive branch the
first `1001` at −3 ends at tick `1677m+8`. The detector checks
every tick. The finite comparison for the quiet branch terminates in
a forward-invariant lock by tick 560.

## One-cell tests

* Flip B−22 at tick 53. This complements the logical head, retaining
  the second slot exactly. In the absence of the extra zero, this
  reverses the stationary decision. With the extra zero, `10` becomes
  `00`, so the tape now empties at 21 and the field still locks.
* Flip B−14 at tick 64. This exchanges the singleton `1` and the
  stopped branch in the display. In the pending case the replacement
  is `01 → 1`. It always reverses the stationary decision. When p=q=1,
  the rescued packet needs 13 extra ticks, at both the sender and
  receiver. No observation date changes.

These tests intervene on the evolved row. The unmodified computation
uses neither intervention.

## Scope and checks

The literal readings at commands 0–23 use fixed times and signed
cells within B−40 through B+34. An occupied slot contributes its
payload, and an unoccupied slot contributes nothing. Commands
24,25,26 plus 3n use dates 162,195,258 plus 258n and stations
B−82−82n respectively. At each station the fixed offsets are
`(+25,+24)`, `(+19)` and `(+2)`. The same slots work for the delayed
packet. The readings advance no logical state. They describe all
commands through first empty or forever, while the stationary
continuation alarm needs only site −3.

This family has eight words and a bounded tape. It does not supply a
general queue or an unbounded wait before a generated decision.
Increasing m increases travel time.

The Lean entry point is `Rule30.CanalBallotPendingTag` in the
`Canal.Ballot.Pending` namespace. `machine` combines the natural readings
and stationary detector. `Seed.cause`, `Seed.display`, `Seed.firstEmpty`,
`Seed.infinite`, `Seed.deliver`, `Seed.deny` and `receiver` cover the raw
signals, interventions and all future ticks. `headChange` and
`decisionChange` identify the exact one-cell interventions.

```sh
lake build Rule30.CanalBallotPendingTag
python3 -m research canal_ballot_pending 001 --trial head
python3 -m research canal_ballot_pending 111 --trial decision
python3 -m unittest discover -s tests -p 'test_canal_ballot_pending.py'
```
