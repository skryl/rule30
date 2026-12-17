# A stationary cyclic tag write on both a terminating and an infinite run

Watch **sites 6 through 10** on every Rule 30 tick from initialization.
The first **11100 or 00111** occurs on the very command where the
physical tape first becomes empty. Both words stay absent forever
on the live branch. No clock or moving cursor is needed for this test.

The ordinary cyclic tag table is **(1, ε, 11)**. The accepted input
forms are

    (010) raised to 26(n+1) copies, followed by 0, 1 or 11

for any natural n. The prefix can be arbitrarily long and performs
no appends. After it, the same head writes a one on both positive
inputs. One branch consumes its own write and empties. On the other
branch the new bit waits behind an older one, reaches the head, and
causes a pair write. The three commands then repeat forever.

At each n the two positive seeds differ at **one initial site**.
There is also a one-site control on the actual pending bit on
**every** live lap, long after the initial input has been consumed.

## Three stationary alarms

Write T = 286(n+1)+9. A command ending in an empty tape leaves the
source halted at the next command boundary. That next boundary is
the date in the first column below.

| Suffix | First empty and first five-site hit | First 111 ending at site 4 over time | First 0011 at −2 through 1 |
|---|---:|---:|---:|
| 0 | T+1, 11100 | T+13 | T+17 |
| 1 | T+2, 00111 | T+24 | T+28 |
| 11 | never | never | never |

The column observer needs just the two previous bits and the new
one. It checks every tick. Site 4 normally repeats a period of eleven.
The western approach can add one extra high, which cannot complete
a triple. The proof covers the startup, contact and infinite future.

## The command aperture

Use phases 0, 1 and 2 at ticks 9+11r, 10+11r and 11+11r respectively,
beginning at r = 0. These dates describe the logical commands. There
is no intervention in the Rule 30 trajectory.

| Phase | Read | Appendant on one | Duration |
|---|---|---|---:|
| 0 | Site 8 | 1 | 1 |
| 1 | If site 10 is high, complement site 9. Otherwise complement site 8. | ε | 1 |
| 2 | Site 8 | 11 | 9 |

The clock rotates after each command, including zeros. All three
rules remove the head first and append nothing on zero. On each
prefix triple the raw heads read 010. The only one uses the empty
appendant. At T the positive inputs have a head one at 8 and a
high at 9. A high on either 10 or 11 indicates a second item.
Both are low in the terminating singleton.

| Tick | Suffix 0 | Suffix 1 | Suffix 11 |
|---|---|---|---|
| T | 0 | 1 | 11 |
| T+1 | empty | 1, newly written | 11, older then new |
| T+2 | | empty | 1, newly written |
| T+11 | | | 11, both from the pair write |

The following local facts distinguish the two uses of a write.

- Site 9 at T+1 stores the **complement** of the input at site 8
  at T. The OR of its other inputs is high. Changing the head
  alone therefore changes the actual write.
- On the singleton, site 10 at T+1 is high. The next command
  reads that very write. The one goes through phase 1, which
  appends nothing. Sites 6 through 10 become 00111 at T+2.
- On the pair, site 10 at T+1 is low. The older one is read on
  complemented site 8 while the new one waits on complemented
  site 9. The raw triple at 7, 8 and 9 is 100. Rule 30 writes a
  high at 8 on the next tick and phase 2 consumes it. The active
  input at T recurs nine ticks later at T+11. These local facts
  hold again at every T+11j.

## Single-site controls

**Remove a pending write.** At U = T+11j+1 of any live lap, change
site 9 from zero to one on a separate copy. This changes the stored
pair from 11 to 10. The older read is unchanged. Phase 2 now reads
zero at U+1 and omits its pair write. The changed tape is empty at
U+10. The first site-4 triple after the edit completes at U+12.
The first stationary 0011 after the edit is at U+16.

The exact five-site test above is for the unedited family. On this
diagnostic, a five-site hit can occur early. For n = 0 and j = 2,
the edit is at 318, that test first hits at 322 and the changed
source empties at 328. The two other reports arrive at 330 and 334.
The ordinary source simulation uses the fixed four-cell event.

**Insert the second item.** At T on the terminating singleton,
raise either site 10 or site 11. The head at 8 stays high and the
length flag changes. Both choices install the full recurring pair
invariant, with no future 0011. The pending-bit control remains
available on every subsequent lap.

## Installation

Use the [Counter Race cancellation fields](../counter_race_cancel/README.md).
The coordinate convention is low site first. All three seeds at
a given n have the same interval and the same exteriors.

    first site = 6 − 143·(64(n+2)+1)
    end site, exclusive = 16 + 143·(n+2)

The western exterior has period 143 and the east is blank.

| Suffix | Original cancellation row | Further change at tick zero |
|---|---|---|
| 0 | seed(n+1,n) | None |
| 1 | seed(n,n+1) | None |
| 11 | seed(n,n+1) | Raise site 14+143(n+1) |

On the last row the extra high changes 10100 into 11100 on the
earlier eastern boundary. This launches a real approaching front.
The unchanged later wave and the rest of the eastern tail are
allowed by the stationary invariant. The loader uses the length
and suffix of the input, with no execution of the tag table.

[Sound Stride](../../compass_bell_seven_sound/stride/README.md) also gives an
unbounded approach followed by a finite-capacity restart. Here the
controller reads the same absolute sites throughout, the five-site
event occurs at the empty command, and a generated item is consumed
even on a terminating input. The active queue after the approach
still has at most two items. The prefix is rigid and the last one
or two bits already determine the outcome. This gives neither
arbitrary tag inputs nor an unbounded writable queue. In particular,
the missing invariant is a way to append behind arbitrarily many
independently editable older items and reuse the same receiver.

## Verification

```sh
lake build Rule30.CompassGrowthCounterRacePairTagResult
python3 -m research compass_growth_counter_race_pair_tag 0 1
python3 -m research compass_growth_counter_race_pair_tag 0 11 --laps 100
python3 -m research compass_growth_counter_race_pair_tag 0 11 --erase 2
python3 -m research compass_growth_counter_race_pair_tag 0 1 --insert 10
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_race_pair_tag.py'
```

The replay advances an exact ordinary Rule 30 cone. It samples all
detectors on every tick before checking the observed instructions
against the ordinary source. The finite replay horizon limits only
the demonstration. The [Lean entry point](../../../Rule30/CompassGrowthCounterRacePairTagResult.lean)
uses namespace
`Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag`.

| Theorems | Guarantee |
|---|---|
| `encoded`, `uniform`, `one_input`, `joined` | Encoding and the initial single-site switch |
| `At.head`, `At.advance`, `simulation`, `timeline`, `exact_time` | Every ordinary instruction, actual head and aperture timing |
| `result`, `short`, `late`, `busy`, `earliest` | Halting, both later reports, exact emptiness and infinite silence |
| `Loaded.write`, `Loaded.follow`, `Waiting.override` | Local bit dependence for both possible values |
| `singleton`, `laps`, `Block.terminal`, `insert` | Terminating write, infinite control and separate causal edits |
