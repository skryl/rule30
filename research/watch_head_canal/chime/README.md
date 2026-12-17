# A Queue write of 0110 reaches the period-13 oscillator

[Watch the write](https://rule30.computer/#circuits?demo=growth&mode=qflag&t=170) ·
[See the first loss](https://rule30.computer/#circuits?demo=growth&mode=qflag&t=1169) ·
[Change the rule](https://rule30.computer/#circuits?demo=growth&mode=qflag&word=RULE&t=170)

On this fixed 41-bit installation the marked Queue command appends
0110. At tick 170 the four generated data cells actually hold
0110. The first lost return of site 0 occurs at tick 1169. Changing
those four cells to **any of the other fifteen words at tick 170**
keeps the oscillator intact forever. The positive run has no edits.

This uses the same reserved word as [Siren](../../compass/siren/README.md) in a
one-command experiment. It does not implement Siren's reproducing
table or identify the first mark of an arbitrary cyclic tag program.

See the [damaged and repaired write](../chime_repair/README.md)
and [the positions of both queue ends](../../compass_queue/binary_drift/README.md).

## Initial row and actual write

Use the period-533 Canal wall through site 0, the low bit of
`0x1af8786329c` at site 1 through the high bit at site 41, then
zero forever. The raw program is (0110, empty, empty, empty), marked
phase zero, started on the singleton 1. The moving clock has period
2, header at 39..42, and initial Binary age 9. The alternative
singleton 0 clears site 33 only. The program table contains 0110 at
time zero. The future four data rays initially carry 0001.

| Tick | Binary age | Queue | Physical observation |
| ---: | ---: | --- | --- |
| 0 | 9 | 1 | Site 33 is high. The marked command begins. |
| 170 | 94 | 0110 | Sites 201, 200, 198, 195 read 0, 1, 1, 0. |
| 182 | 100 | 110 | Sites 212, 210 still carry both ones. |
| 1161 | | | First accepting port sample after 88 misses |
| 1168 | | | The 16-cell regenerative packet reaches site 0. |
| 1169 | | | At −3..0 the expected 0011 becomes 0010. |

The Queue's first command has unique duration 85 clock periods.
Dropping its leading zero takes six further periods. Reading the
Binary parser on every period gives command index 1 and tape 0110
exactly when the elapsed period count is 85 modulo 1024. The Queue
observer is passive. The fixed four-site alarm and the failure of
site 0 to return after 13 steps each work without that observer.
The first disagreement compares ticks 1169 and 1156.

## All assignments on one common history

In all sixteen experiments the row through tick 169 is identical.
At tick 170 only the four named data cells may be replaced. Each
subsequent tick is ordinary Rule 30. For 0110 all four replacements
are identities. Each other history reaches a closed prefix after
the tick shown below. Before closure, every tick is checked for
silence. The invariant then covers every future tick with arbitrary
upper inputs and includes all comparisons across the intervention.

| Assignment | Lock | Assignment | Lock |
| --- | ---: | --- | ---: |
| 0000 | 1079 | 1000 | 1326 |
| 0001 | 1183 | 1001 | 1027 |
| 0010 | 1079 | 1010 | 806 |
| 0011 | 1092 | 1011 | 806 |
| 0100 | 962 | 1100 | 806 |
| 0101 | 806 | 1101 | 806 |
| 0110 | first loss 1169 | 1110 | 1027 |
| 0111 | 806 | 1111 | 988 |

Two separate later interventions on the same unedited history also
veto the break. Flipping site 212 alone at tick 182 yields lock at
1027. Flipping site 210 alone at tick 182 yields lock at 806.

## Why context matters

The translated four-ray word alone is insufficient. On the original
positive row it already appears at ticks 9, 11 and 112. The following
separate controls each change a single cell at **time zero**.

* Clearing site 33 gives the negative singleton. Both rows still read
  0110 on the four translated rays at tick 112. This negative locks
  at 130.
* Clearing header site 40 leaves the same 0110 on the exact four
  sites at tick 170 and gives permanent lock at 221.
* Clearing header site 41 still yields the first lost return at 1169.

Thus the all-sixteen comparison proves exact dependence on the four
simultaneous values **in the displayed context**. The header controls
change the program. A reserved symbol in the source language need
not be absent as a bare pattern between Queue launches.

## Check

Run `python -m research watch_head_canal_chime` for the ordinary light-cone
replay and `python -m unittest test_watch_head_canal_chime` for
cross-checks. Run `lake build Rule30.WatchHeadCanalChimeResult` for
the Lean proofs. In namespace
`Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime`,
`issue` proves both genuine raw moves and both data observations,
`writes` proves the receiver and all sixteen outcomes,
`untouched` excludes collateral edits, and `controls` proves the
two silent histories with matching four-ray readings.
