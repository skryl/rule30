# Generator decisions and later writes

Use exactly the [Priority](../priority/README.md) board, with
the same program `("1","")`. Mark phase 1. Now no original command
is marked. The first mark, when present, is a generated one. Which
command generates it can vary. The detector still responds to the
earlier decision to generate that symbol.

At separation `n = 428` every positive alarm comes after the first
generated mark.

| Tape | Generated tape | First write tick | First marked tick | Alarm tick |
|---|---|---|---|---|
| `000` | Empty | None | None | Never |
| `001` | `1` | 6326 | 6326 | 55795 |
| `100` | `1` | 6146 | 6578 | 55509 |
| `101` | `11` | 6146 | 55474 | 55509 |

The physical generator is selected at tick 0 or 54. For `101` the
first append completes at tick 6146 and a second append finishes
at tick 55474. The signal is already travelling before either
append finishes. The proof verifies all three raw Queue commands.

## Which intervention matters

On any positive branch, change only the moving tap for the first
generated symbol at any tick from its write through its first marked
read, inclusive. Its physical value at the marked read reverses.
For every separation `n ≥ 428` the first stationary alarm time stays
exactly the same. On `000` the receiver is already locked by tick 377.
At the empty boundary at tick 438 an edit of that address cannot
create an alarm.

This separates correct detection from the stronger claim that a
generated write causes the alarm. The causal controls are the
earlier candidate cells isolated by `Priority.independent`. The
marked command and the physical detector agree on all four tapes.
The late tap edit demonstrates why this version cannot be used
as a direct sensor of that generated write.

The protection lemma is general. Once a packet is issued at site
`p`, at any later tick up to a chosen downstream arrival the whole
continuation strictly above `p+104` can be replaced arbitrarily.
The same first arrival and packet regeneration still follow.
A locked receiver admits the corresponding replacement above
`p+11` forever.

## Replay

```sh
python -m research watch_head_canal_copy 428 --diagnostic
python -m unittest discover -s tests -p test_watch_head_canal_copy.py
```

The record shows the initial write value before a diagnostic edit
and the later read value after any edit at that tick. The optional
diagnostic runs each have a single intervention. Ordinary runs
have none.

Import `Rule30.WatchHeadCanalPriorityCounter`. The relevant
theorems are `Pulse.protect`, `Locked.protect`, and in namespace
Canal.Priority.Copy, `exact`, `commands`, `written`, `read`,
`timing`, `literal`, `distinction` and `fixedNegative`.
