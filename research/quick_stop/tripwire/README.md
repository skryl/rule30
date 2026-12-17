# Tripwire

[Watch the delivery](https://rule30.computer/#circuits?demo=growth&mode=tripwire&t=154) ·
[Change the relay](https://rule30.computer/#circuits?demo=growth&mode=tripwire&word=100%2F0&t=924)

A write from a moving Queue changes the next instructions of a second,
stationary queue on the **same Rule 30 orbit**. The stationary queue
finishes 42 laps of a two-command loop before it takes the stop branch.
The generated data from tick 154 still control a single physical relay
cell on tick 704 and a rewrite on tick 924.

**The proved outcome here is a timing difference.** Every tested data
assignment eventually breaks the clock. The receiver works for any
number of laps conditionally on the local controls. We do not know
whether this entrance admits infinitely many laps or unbounded finite
delays on ordinary orbits. A universal source controlling that exit
remains open.

## Two computations, one clock

Use the [eleven-tick western field](../free/README.md) through site 0.
Install `0x308378285e20a432328e` starting at site 1 with the low bit
first. Put zeros beyond the last bit. No site is changed after startup
on the ordinary run.

The moving computation uses the [Beat](../beat/README.md) cyclic
appendants 1 and 100. Its first generated one is the head that writes
100. The stationary computation starts with 1 and removes one symbol
every eleven ticks. A singleton one reads a local selector and writes
a new word. All other commands just remove the head.

| Tick | Physical reading | Meaning |
|---|---|---|
| 4 | Site 77 high | The moving computation reads its initial one |
| 22 | Site 93 high | It rereads its newly written one |
| 154 | Sites 224, 220, 219 read 100 | Its new tape is exactly 100 |
| 704 | Site 63 high | A single relay cell distinguishes that delivered word |
| 924 | Sites 21, 24, 25 read 000 | The stationary writer selects 10 instead of its usual 11 |
| 935 | The tape reads 10 | The new pair is physically present |
| 946 | The tape reads 0 | The second symbol is now the head |
| 957 | Empty | The queue stops |
| 978 | Site 3 completes 11101 | First clock break and unique local alarm |

The moving interpreter checks the actual commands and data offsets.
The alarm requires none of that interpretation. Site 3 follows
`10101111100` from startup until an extra high arrives. Simply watch
for `11101` in that column on every tick.

## How the fixed queue works

The low 31 sites alone, `0x2432328e`, suffice for the following
transition theorem. The entire eastern continuation is free. At each
eleven-tick boundary from startup through the first empty tape, read
the sites in this order.

* A low at 10 or 14 means empty.
* Otherwise a high at 19 means a pair. Its first bit is one and
  its second is the complement of site 21.
* Otherwise the tape is a singleton. Its bit is the complement of 16.

While reading **a singleton one** use the following write conditions.

| Sites 24 and 25 | Site 21 | Appended word | Consequence |
|---|---|---|---|
| Both low | High | 11 | The pair reduces back to 1 for another trial |
| Both low | Low | 10 | Then 0, then empty. The clock breaks after 54 ticks |
| Either high | Either value | 0 | Then empty. The clock breaks after 43 ticks |

Since 11 takes one more command to reduce to 1, each successful lap
lasts 22 ticks. For a first later write at lap j, add the displayed
delay to 22j. Both break dates are 21 ticks after the first empty
tape. If no such write occurs, the queue and the original rhythm
persist indefinitely. The eastern continuation supplies the selector
through ordinary evolution. This rule gives a controlled two-symbol
queue. It does not supply independently programmable commands or an
unbounded tape. The [Triplet flag limit](../triplet_limit/README.md)
concerns a different length test.

## Did the moving data actually cause the decision?

For this test start eight fresh copies. On tick 154 set the three
generated cells to each possible word. Then either let the copy run
or force site 63 at tick 704. No other changes are made. The following
table summarizes the kernel proofs.

| Data at tick 154 | Value at 63 before any relay edit | Natural rewrite | Force 63 low | Force 63 high |
|---|---|---|---|---|
| 100 | 1 | 924 | 1012 | 924 |
| All seven other words | 0 | 1012 | 1012 | 924 |

Both routes write 10 and give the entire 10 → 0 → empty sequence.
The late route writes 11 on tick 924 and completes four more laps.
Its empty date is 1045 and its unique alarm is at 1066. The ordinary
route uses exactly the unedited settings. The low 31 cells are
back at the original entrance at 154 and 704. The proof uses the
actual **whole row** at each of those instants, preserving everything
farther east. Both interfaces come from the initial orbit.

The packed runner also tests a **second switch by simulation**.
On tick 856, site 42 carries the value selected at 63. Editing 42
instead of 63 gives the same two rewrite dates on all eight copies.
Editing both is less uniform. With data 111, 63 forced high, and 42
then forced low, the rewrite is at 1056 and the alarm at 1110.
The other 31 combined settings follow the later switch. These extra
site-42 experiments are outside the Lean theorem.

## Verification

```sh
python -m research quick_stop_tripwire --all
python -m research quick_stop_tripwire --lean | diff - Rule30/QuickStopTripwireTable.lean
python -m unittest discover -s tests -p 'test_quick_stop_tripwire.py'
lake build Rule30.QuickStopTripwireResult
```

[Check](../../../Rule30/QuickStopTripwireCheck.lean) and
[Round](../../../Rule30/QuickStopTripwireRound.lean) verify closure under both
possible choices of each free neighboring bit. [Alarm](../../../Rule30/QuickStopTripwireAlarm.lean)
proves the full conditional result for every eastern tail.
[Beat](../../../Rule30/QuickStopTripwireBeat.lean) identifies the genuine
moving commands. [Contact](../../../Rule30/QuickStopTripwireContact.lean),
[History](../../../Rule30/QuickStopTripwireHistory.lean) and
[Result](../../../Rule30/QuickStopTripwireResult.lean) give the data settings,
the single relay, the intervening laps and the unique alarm.
A finite AVX-512 search chose the shared installation for these
experiments. No search or horizon enters the receiver.
