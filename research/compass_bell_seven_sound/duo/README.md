# Two times to emptiness on a common period-13 station

[See a generated zero](https://rule30.computer/#circuits?demo=growth&mode=qduo&t=66) ·
[Watch the clock break](https://rule30.computer/#circuits?demo=growth&mode=qduo&t=714) ·
[Keep writing](https://rule30.computer/#circuits?demo=growth&mode=qduo&word=11&t=714)

A **39-bit patch** with two literal switches gives four inputs for
the cyclic tag program `(0, 11)`. A fixed detector checks **0010 at
sites −3 through 0 on every tick**. It fires exactly when the tape
eventually empties, on these four inputs. On either positive run
the first alarm is also the first error of site 0 against its value
thirteen ticks earlier. The detector needs no launch number or
candidate date.

| Initial tape | First command result | Empty tick and site | Returning trials | First 0010 |
|---|---|---|---:|---:|
| 0 | empty | 6 at 32 | 14 | 207 |
| 1 | 0 | 114 at 133 | 53 | 714 |
| 01 | 1 | never | infinitely many | never |
| 11 | 10 | never | infinitely many | never |

This is a **four-input result**. Both infinite runs visit a
productive cycle of twelve tag commands. Their stationary receivers
enter a closed quiet set by tick 52, before many of those commands
have been executed. Positive runs take at most two commands. The
second switch by itself selects eventual emptiness on this domain.
The example does not solve detection for unbounded tag halting.

## Preparation and motion

Write the tape as `a` when b is 0 or `a1` when b is 1. Use the
[Canal](../../watch_head_canal/overview/README.md) medium through site 0. Starting at
site 1 put this integer in low bit first order, followed by zeros.

```python
0x5ca52e7e9c ^ (a << 33) ^ (b << 26)
```

Sites 34 and 27 initially carry a and the complement of b. The
formula needs no run time, snapshot, inverse evolution or fitting.
The raw appendant bits 011 appear at sites 38 through 40 at tick 1.
The moving Queue clock has period 2 and boundary 36. Its command
durations use the literal table, with lengths 1 and 2 fixed.

Both readings are of the same autonomous Rule 30 orbit. The
moving Queue parser is an external check of the computation. The
stationary detector uses only four cells. Empty parses count along
the actual command path, avoiding unrelated appearances at other
clock ages.

On tape 1 the first command appends a zero. This generated head
is low at **tick 66, site 93**. The next command consumes it, and
the empty delimiter is high at **tick 114, site 133**. On tape 0
the delimiter is high at **tick 6, site 32**. Each delimiter tap
is the rightmost discrepancy between this empty parse and the
corresponding single-zero parse. At the generated head the
comparison is with a single one.

## How the clock breaks

The [Port](../port/README.md) trial repeats every
thirteen ticks starting at tick 17. Sites 1 through 3 read 110.
The next five cells control the return.

| Tape | Last trial tick | Sites 4 through 8 | Integer, low bit first |
|---|---:|---|---:|
| 0 | 199 | 00010 | 8 |
| 1 | 706 | 10001 | 17 |

On tape 0 the leading low suffices. On tape 1 the leading cell
is **high**. The return fails because sites 5 and 6 are both low
and site 8 is high. Either failure gives an alarm eight ticks later.

## Single-cell controls on separate copies

For each listed intervention, complement one cell of the indicated
row and resume autonomous evolution. The oscillator then keeps the
original phase forever. Both the face alarm and the 01 pair stay
absent.

| Tape | Tick | Site | Reading erased or changed |
|---|---:|---:|---|
| 0 | 6 | 32 | empty |
| 1 | 66 | 93 | generated zero |
| 1 | 114 | 133 | empty |
| 1 | 706 | 5 or 6 | final trial |

Erasing a delimiter eliminates every empty parse at that command
time. Erasing the generated head eliminates every zero-head
parse there, even if one changes the address or the rest of the
word in the check. The intervention also changes the physical
result at the distant oscillator.

These effects depend on context. All three moving coordinates in
the table carry the **same three bits, 101**, on both positive
runs. The two later moving edits on tape 0 leave its tick-207
alarm intact. The early edit at tick 6 on tape 1 also suppresses
the later alarm even though its first command is still in progress.
Tape 01 has a high at both candidate delimiter coordinates and
remains quiet. At tick 6 its actual tape reads 1. The experiments
show causal sensitivity at the verified events, without establishing
a mechanism specific to emptiness for arbitrary inputs.

## Reproduction

```sh
python -m research compass_bell_aperture_seven_sound_duo 1
python -m research compass_bell_aperture_seven_sound_duo 1 --edit 66 93
python -m research compass_bell_aperture_seven_sound_duo 0 --edit 66 93
python -m unittest discover -s tests -p 'test_compass_bell_aperture_seven_sound_duo.py'
lake build Rule30.CompassBellApertureSevenSoundPortDuo
```

Python replays a finite cone to the first break or the requested
horizon and reports the first phase-zero lock it sees. The Lean
proof establishes permanent silence by closure of a finite set.
Open `Rule30.Watched.Control.Seven.Edge.Sound.Port.Duo` and see
`result`, `positive`, `slow`, `negative`, `terminalVeto`, `childVeto`,
`localVeto`, `earlyVeto`, `retained`, `indistinct` and `decoy`.
