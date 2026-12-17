# Every head and the first empty report on one column

The cyclic tag program **(0, 10, 1)** has four different outcomes on
its four two-letter inputs. One Rule 30 program realizes them all.
The observer examines only site **−500**, on every tick from startup.
A match says either **head 0**, **head 1** or **empty**. Between matches
the observer reports nothing.

| Input | First eight reports, with – for empty | First empty step | First empty report tick |
| --- | --- | ---: | ---: |
| 00 | 00–––––– | 2 | 58597 |
| 01 | 01101101 | never | never |
| 10 | 100––––– | 3 | 78295 |
| 11 | 110100–– | 6 | 137389 |

The stationary program is identical in every row. The first label
alone selects the initial input. Every return consumes a fresh
instruction, including after exhaustion. There is no deadline at
which an outside observer tests whether the register has stopped.

## A finite, generically checkable condition

For each phase, give a table of up to four nonempty queue words and
one successor index per word. Repetition of entries is allowed.
Index 0 means the empty word. For each entry, deleting its head and
appending the phase's rule on a high must produce exactly the indicated
next entry. The [local obligations](../../../Rule30/DoubleRelayBadgeBook.lean)
do not require a trace or a bound on halting time.
[Periodic tables](../../../Rule30/DoubleRelayBadgePeriodic.lean) have a finite
encoding with common exteriors. The Python loader checks all entries
before installing any input.

Here is the entire [example](../../../Rule30/DoubleRelayBadgeCycle.lean).
The last column lists the four successor indices in order.

| Phase | 1 | 2 | 3 | 4 | Successors |
| ---: | --- | --- | --- | --- | --- |
| 0 | 01 | 11 | 10 | 00 | 1, 2, 3, 4 |
| 1 | 1 | 10 | 00 | 0 | 1, 2, 3, 0 |
| 2 | 10 | 010 | 0 | 0 | 1, 3, 0, 0 |

The theorem `Book.tracks` relates every entry reached to the actual
source. It handles the frozen source phase after halting.
`Book.events` says that a report completes on tick t precisely when
t = 19698i + 19201 and the head at source step i is that report.
`Book.correct` proves the eventual-empty equivalence, and `Book.first`
identifies the very first such report.

## Five surviving labels

Use the [three-packet framing](../mealy/README.md) with a new
permutation table. Send x, x, y with y different from x. If x is
zero the report is empty. Otherwise the head is one exactly when
y is the entry at x of the list **2, 3, 1, 0**, indexed from one.
The decoder checks the three [column events](../../double_tape_pent/five_read/README.md)
at lags 13132, 6566 and 0. There are 18005 samples in its full
trailing window. No phase is passed to this test.

Each row of the [sender table](../../../Rule30/DoubleRelayBadge.lean) is a
permutation of all five labels without a fixed point. For truth
table 1110 the sender exchanges live labels 3 and 4 before encoding.
The receiver still uses the same comparison. The
[transition circuit](../../../Rule30/DoubleRelayBadgeRun.lean) inverts the
permutation, restores the logical label, applies its transition
and prepares the following instruction's label. Neither the
commands nor the terminal test depend on which label is present.

## Triggering a halt after arbitrarily many real rewrites

The unedited 01 orbit remains productive, cycling through
**01 → 1 → 10 → 01**. The last step deletes the 1 of a generated
10 and appends 1 behind its zero. At any return k, changing only
**site −301 at tick 59094k + 663** redirects the current 01 entry
to 11. [The restart theorem](../../../Rule30/DoubleRelayBadgeRestart.lean)
covers the entire observed history, including windows crossing the
change. [The example proof](../../../Rule30/DoubleRelayBadgeLate.lean)
identifies every output and the first empty report exactly **136726
ticks after the change**. The same unedited seed works for every k.

```sh
make orbit_fast preload_fast
python3 -m research double_relay_badge
python3 -m research double_relay_badge --steps 11 --lap 1
python3 -m unittest tests.python.double_relay.test_double_relay_badge
lake build Rule30.DoubleRelayBadgeLate
```

The late edit is a causal comparison. The table at the top uses
ordinary unedited orbits. The number of words per phase is fixed,
even though their lengths need not be small. A growing general
queue would need a scalable physical representation.
