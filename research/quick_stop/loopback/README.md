# A two-symbol cyclic tag queue with an eleven-tick turnaround

[Watch a rewrite](https://rule30.computer/#circuits?demo=growth&mode=loopback&t=11) ·
[Watch the alarm](https://rule30.computer/#circuits?demo=growth&mode=loopback&word=10&t=43)

**Loopback** uses a fixed read head at site 22. Each command consumes
one bit in eleven ordinary Rule 30 ticks. A one may write two more
bits. The alarm looks only at site 3, on every tick from startup.
Before the first empty tape it repeats `10101111100`. **Exactly
21 ticks after the queue first empties**, a zero becomes a one,
completing `11101` for the first and only time. On inputs that give rise
to an infinite loop the original rhythm persists forever.

The cyclic table is **(ε, 11)**. On a zero, both phases append
nothing. A one appends nothing on even commands and two ones on
odd commands. The program accepts all seven initial tapes through
length two. The table and the capacity are fixed.

| Initial tape | Later tapes at eleven-tick intervals | First empty | First alarm |
| --- | --- | ---: | ---: |
| ε | Halted | 0 | 21 |
| 0 or 1 | ε | 11 | 32 |
| 00 or 10 | 0, ε | 22 | 43 |
| 01 or 11 | 1, 11, 1, 11, … | Never | Never |

## What a read or write looks like

Check for `001` at sites −2 through 0. This marker occurs exactly
at every command boundary from initialization through the first
empty tape, or forever on a running tape. Read the following
cells on that same row.

| Site | Interpretation |
| ---: | --- |
| 18 | Low means empty. |
| 21 | High means one item, low means two, provided site 18 is high. |
| 22 | Head bit, if any. |
| 23 | Complement of the second bit, when present. |
| 24 | A control bit. On a live tape, sites 21, 22 and 24 all high means append 11. |

The [step theorem](../../../Rule30/QuickStopLoopbackStep.lean) reads these
actual sites, proves the write condition and then identifies the
complete successor tape. All the pins use absolute sites. A clock
comparison or a pulse at the right phase alone would be weaker
evidence. The return is reproduced with three separate diagnostic
changes as well.

* At any new pair on a running orbit, change **only site 23**.
  That pair now reads 10. Site 22 drops from the usual one to
  zero on the next command. The next two tapes are 0 and ε.
  Site 3 breaks 43 ticks from the change.
* At any following singleton one, change **only site 22**. Now
  the command reads zero and writes nothing. The tape is empty
  eleven ticks later. The alarm follows 32 ticks from the change.
* Instead, at a singleton one change **only site 24**. The tape
  still reads 1, but no pair is appended. The same empty tape and
  alarm follow as for the previous change.

These controls work on every traversal, including arbitrarily
late ones. They are comparisons made on separate copies of the
running row. The original queue gets no assistance or changes.

## How to reproduce it

Place `11001` at sites −4 through 0. Continue west on the fixed
143-cell background from [the oscillator](../free/README.md).
For sites 1 through 35 use these integers in low-site-first
order. Put only zeros east of 35.

| Tape | Integer |
| --- | --- |
| ε | 0x30ac85a8e |
| 0 | 0x5a5a8e |
| 1 | 0x7a5a8e |
| ab | 0x1e00a5a8e XOR (a × 0x62a00000) XOR ((1−b) × 0x8400000) |

The two input masks are disjoint. The first bit changes sites
22, 24, 26, 30 and 31. The second bit changes 23 and 28.
In a repeated traversal, sites 21 through 27 read 79 at the
singleton and 42 at the pair, packed with site 21 least
significant. During every such traversal, the proven neutral
set of the oscillator protects site 3. The second symbol is
consumed and generated afresh on each lap. The construction
does not provide independent choices of later appendants, or
storage for longer tapes.

```sh
lake build Rule30.QuickStopLoopbackResult
make orbit_fast
python -m research quick_stop_loopback --turns 100 --edits
python -m unittest discover -s tests -p test_quick_stop_loopback.py -v
```

The namespace is `Rule30.Quick.Stop.Free.Port.Loopback`.
[Code](../../../Rule30/QuickStopLoopbackCode.lean) gives a 40-cell encoding
and a simulation of the actual cyclic table. [Time](../../../Rule30/QuickStopLoopbackTime.lean)
gives the local marker, alarm and infinite clock theorem.
[Result](../../../Rule30/QuickStopLoopbackResult.lean) proves every return
and the three causal tests. The independent replay checks the
raw Rule 30 cone for a finite number of ticks.
