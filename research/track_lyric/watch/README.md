# One raw bit per tick

For an arbitrary list of bits p, [Append](../../../Rule30/PentaTollEastStrikeGridFifoAppend.lean)
runs an ordinary Rule 30 orbit on the installation `(Append.install p).row []`.
The initial FIFO is p. Each slot pops a head. The first one appends two
ones. Thereafter only a singleton one can append the pair. The two
generated ones therefore return to the front after every unread input
symbol has gone. The machine drains exactly when p contains no one.

The same address reads the [010 Latch](../interval/README.md)
on a different installation after an unmodified input-tape pass.
[Chase](../chase/README.md) gives a one-bit path restricted to
sites −1, 1 and 2 on the Copper Lyre board.

## The address calculation

At each tick t read one cell and report on a high. Use

```
x(t) = −8       if (t & 524287) = 69556
       t + 8    otherwise
```

The address needs no length, input bits, program, queue history, or
earlier observations. The unbounded jumps matter. The path travels
ahead of the rightmost possible high between visits to the pin.
The initial data lie to the west of site 8, so the idle readings are
zero by finite propagation. On a visit, the raw pin is high exactly
when the physical queue was empty at that slot's boundary.

[Leap.pulse, train, wait, anytime and consecutive](../../../Rule30/TrackLyricLeapQueue.lean)
give the following exact laws, including startup.

| Initial FIFO | All raw ticks when a high occurs |
| --- | --- |
| empty | 69,556 + 524,288 n |
| 00 | 1,118,132 + 524,288 n |
| 01, 10 or 11 | none |
| L zeroes | 524,288 (L+n) + 69,556 |

Here n ranges over the natural numbers from zero. Once the FIFO has
drained, a listener beginning at any tick waits at most 524,287 ticks.
It can stop after the first high. The two-address formula uses no
precomputed table. [Leap.stem](../../../Rule30/TrackLyricLeap.lean) also covers
the variant which appends only from a singleton one.

This is an unbounded family with a finite control bit and a particular
append rule. Its exhaustion language is regular. The universal Latch
still needs a sender that activates a physical register soundly.
The [eight-rule obstruction](../path/README.md) concerns a different
installation with two blank tails.

## A periodic lookup when the eastern extent is unbounded

[Drain](../../../Rule30/PentaTollEastStrikeGridFifoDrain.lean) has a different,
bounded FIFO with a raw external pickup. It admits an arbitrary finite
eastern patch. For it, there is a fixed periodic one-cell path whose
addresses are all bounded. The table only depends on the fixed western
stock. At residue 69,556 modulo B = 524,288, read site −8. For every
other residue d, read site −B−r, with r the first nonnegative integer
where the common western stock has a low at that phase.

[Look.low](../../../Rule30/TrackLyricLook.lean) proves that r ≤ 2B. A block
of ones from −3B to −B at phase d would leave the center at −2B low
after another B ticks. The returning west forces the center to have
kept its former high. The contradiction gives a finite search. An
entire vector of addresses can be precomputed once. The path uses
the low 19 bits of time to read one entry, followed by one physical
bit read. No table entry contains the result of a FIFO computation.

[Watch.pulse](../../../Rule30/TrackLyricWatch.lean) and
[Watch.first, wait and late](../../../Rule30/TrackLyricWatchQueue.lean)
give exact reports at B k + 69,556 for every empty slot k and nowhere
else. [WatchControl.switch](../../../Rule30/TrackLyricWatchControl.lean)
gives a separate table for the two Reference control families. Changing
only initial site 7 switches from perpetual silence to the train
593,844 + B n, for every eastern patch.

With a fixed [guard](../../../Rule30/PentaTollEastStrikeGridFifoGuard.lean)
of m pairs of slots, [WatchDelay](../../../Rule30/TrackLyricWatchDelay.lean)
supplies a finite initial address vector before the same recurring
table takes over. Its startup safety is unconditional. A returning
western row with a known high cannot contain a gap of zeros longer
than twice its return period. The first high after such a gap would
enter the gap after one period. [Far.before](../../../Rule30/TrackLyricFar.lean)
uses the resulting distant high at restart to certify a low before
restart. This vector depends on the chosen guard duration.

A single periodic table independent even of m suffices under the
finite condition in [WatchGuard.Certified](../../../Rule30/TrackLyricWatchGuard.lean).
An address between −2B+1 and −B sees at most three future commands.
The only relevant words consist of zero, one, two or three inhibited
slots followed by enabled slots to length three. We looked for a
common low on the four stems at every phase.

The same approach works on all Append inputs, including nonempty
eastern patches, under the finite check in
[WatchAppend.Certified](../../../Rule30/TrackLyricWatchAppend.lean).
The eight legal pairs of western commands can be tested with three-slot
stocks `000 100 010 110 0ER 1ER ERR RRR`. Here E marks the end of the
original word and R is the recurrent tail. The first 69,537 cells of
the third slot are independent of the following input letters within
each class. Our scan kept 8,192 cells of that slot, and every common
low was already present in the first 256 offsets. No entry depends on
the input word, its width, or the eastern extension.

| Table | Raw phases | Largest measured r | Bytes in replay |
| --- | ---: | ---: | ---: |
| Drain | 524,288 | 18 | 327,680 |
| Shared Guard | 524,288 | 43 | 524,288 |
| Shared Append | 524,288 | 211 | 524,288 |

These three offset bounds are finite numerical checks.
The addresses for Drain use five bits each, little endian. The Guard
and Append tables each use one byte per phase. Their SHA-256 digests in this order are

```
834c958b2b84b3be5642ea7a19f700d8f15fb7be0f5db7546d8e875c78dc250b
ccbd0e283ae69cd4e5ac01cdd263d033b6136ccaaf400594361df31688286351
2d631aa9326eaa13e7dd192e1c8dad861cf9cbb2e5a064ed469cb820c4815f8f
```

## Why the literal eight-rule payload fails

The [physical bridge](../../../Rule30/PentaTollEastStrikeGridFifoBridge.lean)
asks for a real terminal delimiter to reach the waiting FIFO.
Reading a physical empty flag accurately does not establish this
delivery. The unchanged, unguarded literal prefix from the fixed
CM2 compiler actually gives a false positive.

The test uses the west of Drain, packet `01001100` on sites 0 to 7,
then `0000` and 37,098 copies of `0100000000000000`. The raw bit at
tick 593,396, site 168 is **one**. The rightmost site in its cone is
593,564. The shared prefix ends at 593,579, so changing either the
CM2 input or any auxiliary suffix cannot alter it. This one measured
bit is the explicit hypothesis of
[DrainWitness](../../../Rule30/TrackLyricDrainWitness.lean). Lean proves that
the FIFO then contains a singleton zero in slot 2 and first drains
in slot 3. Every literal installation gives the identical one-bit
train 1,642,420 + B n. Both the stationary sparse probe and the
two-sample sweep also fire. Even the example-3 loop from (0,0,0)
produces the same reports. Repeated observations cannot separate
these cases. This counterexample concerns the specified unguarded
placement.

## Replay

```sh
lake build Rule30.TrackLyricLeapQueue Rule30.TrackLyricWatchDelay Rule30.TrackLyricWatchControl Rule30.TrackLyricDrainWitness Rule30.TrackLyricWatchAppend
make orbit_fast preload_fast
python -m research penta_toll_east_strike_grid_append 00 --count 4 --leap
python -m research penta_toll_east_strike_grid_append 10 --count 4 --leap
python -m research track_lyric_path
python -m research track_lyric_path --guard
python -m research track_lyric_path --append
python -m unittest discover -s tests -p 'test_track_lyric*.py'
```

The three table generators use full finite cones and can take several
minutes on a single CPU. Add `--output FILE` to save the table.
