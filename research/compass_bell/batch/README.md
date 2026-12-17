# One physical comparison for each generated record

A single Rule 30 trajectory compares any finite list of pairs of bit
strings. Write `101/11 1111/0000` for two records. The first has two
ones on either side. The second has four on the left and none on the
right. The tag program can distinguish these counts only after it has
generated three successive queues.

Watch **01 at sites 0 and 1 on every tick**. If the first marked head
is at tag step j, the first alarm occurs at tick **100j + 1**. Equal
counts in every pair give permanent silence. The detector needs no
record index, launch schedule or timing information.

**What the encoder does.** It counts the ones in each field, extracts
all the binary digits and prepares the durations from the counts. It
never tests a pair for equality or searches for a mark. Rule 30
performs every reached comparison. The operands for later comparisons
are already encoded at tick zero. For example, replacing `101` with
`110` changes no cell. The input grammar is regular, the marked
language on these inputs is nonregular, and its decision procedure is
finite on every input. Universality remains open.

## Read the original tape

Use the six [Digits](../digits/README.md) appendants
`ε, 010, ε, 100, 010, 001`. Start at phase zero. A one at phase
two is marked. A record has two fields of arbitrary length, including
zero, separated by a slash and terminated by a semicolon. The empty
list of records is also valid.

| Input symbol | Six tape bits | Triple appended during the first pass |
| --- | --- | --- |
| 0 | 000000 | None |
| 1 | 000100 | 100 |
| / | 000010 | 010 |
| ; | 000001 | 001 |

Every original bit at a marked phase is zero. After this first pass a
record with weights m and n has become m copies of `100`, then `010`,
then n copies of `100`, then `001`. The generated record occupies
3(m+n+2) steps. Each triple starts at phase zero or three. Only phase
three copies a `100`. The separator copies at either phase. The end
triple marks at phase zero and copies at phase three.

When m and n have matching parity, the machine therefore writes a fresh
record with counts ⌊m/2⌋ and ⌊n/2⌋ and starts the next record at phase
zero. With different parity the last bit of the end triple is the
first mark. All earlier writes are behind every unread record. This
argument still works with an arbitrary trailing queue.

## See a late mark

```sh
make orbit_fast
python3 -m research compass_bell_batch 101/11 1111/0000
python3 -m research compass_bell_batch 101/11 1111/1111
python3 -m unittest discover -s tests -p test_compass_bell_batch.py -v
```

On the first example, 102 initial commands are unmarked. The next
three passes give these readings.

| Start step | Generated records | Steps of the two record ends | XOR at site 2 |
| --- | --- | --- | --- |
| 102 | (2,2) (4,0) | 119, 137 | 0, 0 |
| 138 | (1,1) (2,0) | 149, 161 | 0, 0 |
| 162 | (0,0) (1,0) | 167, 176 | 0, 1 |

At tick 14,896 both operand sites hold one. The XOR is zero four
ticks later. At tick 17,600 the registers at −1 and 2 hold zero
and one. The first 01 appears at tick 17,601. On the second input
the tag queue reaches (0,0) (0,0) at step 198 and repeats forever.
The physical register reaches a permanently silent set.

## Why the physical reports match

The [XOR station](../xor/README.md) runs in a finite patch between
a fixed period-155 background and a blank right tail. It spends 100
ordinary ticks per command, starting with a silent test spanning the
initial generation. Each subsequent test lasts as many command units
as the corresponding generated record. For a record ending at step k,
the low digits meet at sites −1 and 2 at tick 100k if the right digit
is zero, four ticks earlier if it is one. The XOR is at site 2 at
tick 100k. Each miss restores the register and all remaining commands.
The maximum original field length determines how many digit planes
suffice. After that, a surviving nonempty list circulates with both
counts zero in every record. Empty input stays empty.

The time relation is a proof invariant. The alarm is tested at every
ordinary tick. The construction does not recover each intermediate
queue from the physical row, and it does not add a halt detector to
the general [Bell](../overview/README.md) orbit.

## Checked results

All names are under `Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Batch`.

| Claim | Lean source |
| --- | --- |
| A miss preserves the unread suffix and a hit occurs at the last bit | [requeue and fail](../../../Rule30/CompassBellBatchRound.lean) |
| Reaching the zero records gives permanent source silence | [exhausted and match_rounds](../../../Rule30/CompassBellBatchRounds.lean) |
| Unmarked generation and a sufficient digit bound | [generate and enough](../../../Rule30/CompassBellBatchTape.lean) |
| One encoding reads the literal tape | [roundtrip, installed and match_source](../../../Rule30/CompassBellBatchParse.lean) |
| The 100-tick simulation, first alarm time and exact verdict | [initialized, physical, report and verdict](../../../Rule30/CompassBellBatchAlarm.lean) |
| Source and physical operands at each reached comparison | [Pass.register, Pass.next and Pass.sync](../../../Rule30/CompassBellBatchPass.lean) |
| No DFA reading the tag input once predicts the alarm | [nonregular](../../../Rule30/CompassBellBatchLanguage.lean) |

[Replay](compass_bell_batch.py) runs the command-by-command source
interpreter independently of the physical replay. The default
replay restricts the patch to the exact light cone. Use `--full` to
materialize the entire patch and `--backend python` for scalar checks.
