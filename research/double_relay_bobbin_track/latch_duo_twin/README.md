# Two contacts on one Flare gate

A 14-bit header and 29 blank cells suffice for two independent AND
tests. The two decisions share a western medium, a read cell, a
wave shape and a stationary receiver. The first positive contact
determines the first break of the site-2 heartbeat. No reload occurs
between tests.

## Ordinary Rule 30 experiment

Put the Flare period to the west of A, with phase 122 at A. From A
east write the low bit first of the following integer.

```text
0x840 + 256(1-a) + 512b + 4096c + 8192d
```

Fix positions A+14 through A+42 to zero. All higher sites are free.
The four inputs occupy individual cells. For the direct experiment
take A = 227. More generally A ≥ 153 and A ≡ 84 modulo 143 work.

| Tick | Cell | Value |
| ---: | ---: | :--- |
| 2 | A+8 | NAND(a,b) |
| 16 | A | a AND b |
| 38 | A | (a AND b) OR (c AND d) |

When the first test succeeds an age-seven Flare wave reaches the
gate at tick 16. When only the second succeeds that same wave occurs
at tick 38. When neither succeeds the age-six shield at tick 18 holds
for all future time against every eastern continuation.

| First test | Second test | First missing high at site 2 |
| :--- | :--- | :--- |
| true | either | 2A + 14 |
| false | true | 2A + 36 |
| false | false | never |

Force the generated NAND high immediately after tick 2. This changes
exactly one cell when the first test succeeded and changes nothing
otherwise. At tick 16 the gate now reads zero and at tick 38 it reads
c AND d. When both pairs were high, the first missing high moves
exactly 22 ticks later. When only the first was high, the heartbeat
is now permanent. The receiver needs no timer to recognize the break.

## Connection to the padded latch

For disjoint pairs of command indices i, i+14 and j, j+14 with i+14 < j,
the initial mount registers the first three individual samples from
the strict past. The fourth arrives directly on the preserved beam.
All four physical reads survive on the installed orbit. The absolute
contact time is T, the ordinary literal clock date of j+14. Take
A = 1820T + 2372 and add T to all dates in the tables. Every installed
row has the same period-143 western exterior below site 13 and a
blank eastern exterior beyond its finite source.

The 40-command terminal cycle occupies exactly 88 padded commands.
`Twin.train` proves arbitrarily late progressions of high pairs
at that stride precisely on halting inputs with the required last-bit
invariant. `Twin.double_iff` characterizes both successful physical
reports, the second after the one-cell NAND edit. `Twin.Script.inspect`
gives the halting equivalence for the compiled two-register interpreter,
allowing any number of complete terminal cycles between the two pairs.

This is a family of finite installations indexed by the command
choices. Each uses strict histories to prepare its western strip and
three register bits. The unedited orbit has one first break and the
inhibited orbit is a counterfactual. The experiment does not yet
supply an endless sequence of fresh physical contacts from a single
finite initial header.

## Replay

```sh
lake build Rule30.DoubleRelayBobbinTrackLatchDuoTwin
python3 -m research double_relay_bobbin_track_latch_duo_twin
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_latch_duo_twin.py'
```

The short beam replay samples a single fixed site on ticks 0, 1, 2
and 4 to supply a, b, c and d. With T = 4 and A = 643, input
`0x114514515` gives four highs, a first break at 1304, and a break
at 1326 after the edit. The tests also cover all 16 literal headers
with three eastern tails. Finite negative replays check a bounded
prefix. The Lean lock theorem gives permanent silence. The separate
symbolic padded replay exhibits pairs at 1028, 1116, 1204 and later
command indices, avoiding simulation up to their enormous physical dates.
