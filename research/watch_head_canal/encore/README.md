# A generated mark reaches the clock after a literal miss

Two unedited Rule 30 runs share a raw two-entry program, ten moving
addresses, every displayed command date, a western preparation and a
fixed alarm. In both, an unmarked first command **produces** the marked
one. The logical flag is `0110` on both runs. At the first write, a
literal test of its physical cells sees `0110` on one run and **`1010`**
on the other. The latter misses that test. Both write a fresh literal
`0110` at tick 5,774 and first lose the period of site 0 at tick
**3,333,225**.

This extends [Refrain](../refrain/README.md) with a generated
origin and a naturally missed literal. Each test of the four *later*
cells keeps the preceding computation intact. Any of the other fifteen
values prevents the alarm forever. Placing `0110` on the same cells at
the same time on a zero-input control also leaves the oscillator intact.
The receiver depends on context.

## One physical history

The source program has appendants `1` and `0110`, with phase 1 marked.
A zero input drains and never marks. A one writes one and exposes it at
the marked phase. The second rule then writes the reserved word. A
generated one from that word causes the same rule to write it again.

| Tick | Logical tape | Direct cells | Miss cells |
| ---: | --- | --- | --- |
| 0 | 1 | Future mark tap low | Future mark tap low |
| 18 | 1 | Generated mark high | Generated mark high |
| 358 | 0110 | 0110 | 1010 |
| 382 | 110 | Reread tap high | Reread tap high |
| 5,774 | 100110 | New tail 0110 | New tail 0110 |

The two-entry Binary parser certifies all four moves and the resulting
queues. It accounts for the initial calibration of each moving cell.
Consequently the miss is a real mismatch of the raw levels at the
first write while the decoded computation remains correct. No bit
was changed by a tester.

For the complete [Siren](../../compass/siren/README.md) continuation, the single
`0110` appendant is already present in this header. Starting at the
generated mark, its one-rule clock has stride four instead of two,
accounting for the first consumed command. Lean proves this view uses
the exact row at tick 18 and the same subsequent Rule 30 history.
The two-entry view also executes through the second write. Beyond that
point the one-rule view describes Siren. Continuing to alternate the
original two entries would give a different program.

The full padded Siren source starts on `1000`, regenerates `1000` after
four pops, then reaches `0110` after eight. The compact view skips two
groups of three padding zeros. Every subsequent tape agrees, even in
the middle of a flag. At compact suffix pop `1+4k` the calibrated
parser reads `k+1` flags. This observation is passive. The fixed
detector uses neither moving addresses nor command dates.

## Locations and tests

The 1,048,968-site patch starts at 1, with a period-533 wall on the
west and zeros on the east. Its last 41 cells begin at `q = 1,048,928`.
Read the low bit first. Set bit 31 to the input in either base word.

| Setting | Base word | Singleton input site |
| --- | --- | ---: |
| Direct | `0x1a9485b13c8` | 1,048,959 |
| Miss | `0x1a95b967144` | 1,048,959 |

The common program occupies sites 1,048,965 through 1,048,969.
The last zero lies in the periodic tail. The direct and miss settings
differ in calibration below the singleton bit. For each setting the
input and control differ only at that bit. To find a data ray on tick
`t`, add `q+t` to one of the offsets in tape order.

```text
31 29 28 23 22 20 16 15 13 11
```

* At tick 18 the generated mark is at site 1,048,975. Flipping the
  mark low prevents the alarm. Forcing it high on the zero control
  also leaves the clock intact.
* At tick 358 the first logical flag uses offsets 28, 23, 22, 20.
  At tick 382 its first one is read at site 1,049,333. Flipping that
  reread low prevents the alarm.
* At tick 5,774 the new flag uses sites 1,054,718, 1,054,717,
  1,054,715 and 1,054,713. Exactly one of the sixteen assignments on
  the positive history allows a break. The same assignment on either
  control stays quiet.

An intact run launches a regenerative packet at site 1,051,199 on
tick 25,793. The remaining 25,639 stations take 129 ticks each. After
256,400 quiet port samples, the port admits the signal at 3,333,217.
Sites 0 and 1 first read `01` at 3,333,224. Site 0 then disagrees with
its value thirteen ticks earlier. The proof covers every tick of
each history, including the period comparisons that cross an edit.

A missed literal on this fixed schedule is weaker than a failed
transmission on an independently timed channel. This construction
does not isolate an earlier westbound packet, handle an arbitrarily
late source mark or guarantee that some future flag always gets
through. Universality remains open.

## Reproduce

```sh
make preload_fast orbit_fast
python -m research watch_head_canal_encore direct all --preview
python -m research watch_head_canal_encore miss all --preview
python -m research watch_head_canal_encore miss 1 --scan
python -m research watch_head_canal_encore miss 0 --edit forge --scan
python -m unittest discover -s tests -p test_watch_head_canal_encore.py
lake build Rule30.WatchHeadCanalEncoreResult
```

The [runner](watch_head_canal_encore.py) checks 42 launch neighborhoods
on scalar and accelerated light cones. The two displayed full scans
use the absolute detector on every tick through 3,333,224. The
[Lean result](../../../Rule30/WatchHeadCanalEncoreResult.lean) supplies the
all-time conclusions. See [source correspondence](../../../Rule30/WatchHeadCanalEncoreSource.lean),
[shared clock](../../../Rule30/WatchHeadCanalEncoreClock.lean), [raw contacts](../../../Rule30/WatchHeadCanalEncoreContacts.lean)
and [oscillator histories](../../../Rule30/WatchHeadCanalEncoreHistory.lean).
