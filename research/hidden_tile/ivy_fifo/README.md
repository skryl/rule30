# A whole cyclic tag tape at two cells

The [Ivy](../ivy/README.md) packet can hold one of four complete
cyclic tag tapes. The same two physical cells give the tape again
after every **194945** ticks of Rule 30. A fixed word at site **0**
reports the empty tape and only the empty tape. Both the word and
the duration of a source step are independent of program length.

| Sites 16860 and 16863 | Tape | First symbol |
| --- | --- | --- |
| 00 | ε | absent |
| 01 | 01 | 0 |
| 10 | 1 | 1 |
| 11 | 11 | 1 |

The [source](../../../Rule30/Simulation.lean) is the repository's
`CTS.next`. It deletes the head and appends the current instruction
only for a one, then advances the phase. An empty tape is absorbing.
For every program, [Fifo.installation](../../../Rule30/HiddenTileIvyQueue.lean)
supplies one finite patch encoding with common periodic exteriors
for all four inputs. Its guarantee applies to every source trajectory
that stays in the table above.

A sufficient [syntactic condition](../../../Rule30/HiddenTileIvyGuarded.lean)
works for all four inputs. Every instruction is ε, 1, 01 or 11.
An instruction of length two must be immediately preceded by ε
and cannot be first. The program length has no upper bound.
For example, with cyclic instructions (ε, 01) an input 11 becomes
1, then 01, then 1, then 01 forever. A starting 1 empties at the
first step. No launch schedule or halt time enters the encoder.

## Where the symbol is used

At turn k let T = 194945k. The two cells above give the tape at
tick T. The [control](../../../Rule30/HiddenTileIvyTape.lean) for this
turn is the same four-entry map every time that instruction
occurs. It is computed from the appendant only. A physical
singleton Queue test reads the current head, using zero when the
tape is empty. The writer is at site 1640 at T + 15977. On a one
it generates a child at site 1733 at T + 16075.

[Loaded.action](../../../Rule30/HiddenTileIvyQueue.lean) proves that the
next tape is the old tail with the instruction appended exactly
when this physical child sample is high. In particular the older
waiting item comes first. The internal Queue test uses the fixed
(1, ε) table on a singleton. The full source tape is stored in the
two-cell register between tests.

A separate diagnostic run flips one reached bit, either the
occupied writer or its generated child. [Loaded.discard](../../../Rule30/HiddenTileIvyDiscard.lean)
proves that the next tape is exactly the old tail. A waiting one
survives even when the replacement symbol is lost. For the guarded
family [Loaded.replay](../../../Rule30/HiddenTileIvyReplay.lean) identifies
every subsequent tape with the cyclic source restarted on that
tail at the next phase. The later empty reports follow this revised
trajectory. Ordinary runs use no external intervention.

## Recognizing exhaustion at every tick

For a ≥ 0 take bit (667 + 10a) mod 101 of
863665196630573900275863889223, numbering from the low end.
Invert samples 0 and 99 only. The 42251 samples from a = 0 through
42250 form the [empty word](../../../Rule30/HiddenTileIvyEmpty.lean).

[Loaded.exhaustion](../../../Rule30/HiddenTileIvyQueue.lean) proves that
this word starts at site 0 exactly at T + 24517 for the turns k
where the source tape is empty. This includes every turn after
exhaustion. The 01 tape has the same head sample as the empty
tape but misses the inversion at 99. The proof excludes false
matches at every intervening tick. A passive observer can start
late and still hear a halt.

The capacity bound is two symbols and the nonempty tapes end in
one. An unrestricted cyclic tag machine may leave this set.
This theorem does not establish universality.
