# A moving Bobbin FIFO and an automatically built Flare entrance

For **every binary input tape** of Bobbin's five-rule program, a single
Rule 30 installation supplies two observations.

* At a genuine FIFO visit, two calibrated moving cells tell whether
  any ones remain. The test works for queues of arbitrary length.
* At tick 29 Rule 30 finishes a resting Flare entrance 13 sites east
  of the original one. The standard stationary site-2 detector will
  report a qualified catch at the new entrance.

[Bobbin.link](../../../Rule30/FlareBobbinLoad.lean) proves both statements on
the same orbit. **Their answers can differ.** On the raw tape
`01000` the FIFO's single residue alternates between 1 and 2 forever.
The replay finds a site-2 break at tick 402 anyway. The unrestricted
installation needs a sender that transmits a valid empty event and
keeps unrelated activity from reaching the receiver.

## What is in the initial row

Start with [Bobbin's exact FIFO of one positions](../../forward_loom_bobbin/fifo/README.md).
Keep each one position modulo five in order. The write position q is
the initial tape length modulo five. A single pop consumes the next
one and appends the residues it writes. A run with no ones left
uses up its remaining zeros in finite time.

| q or residue | 0 | 1 | 2 | 3 | 4 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Nonempty write tag | 5 | 1 | 2 | 3 | 6 |
| Empty write tag | 16 | 4 | 0 | 8 | 12 |
| Stored digit of a one position | 5 | 3 | 2 | 1 | 4 |

Encode a nonempty FIFO as V, the write tag plus eight times the
base-eight integer whose digits are the stored residues, first one
least significant. For an empty FIFO V is just its empty write tag.
Swap the two lowest octal digits of V. XOR the result with `0xeb`
and put it above the fixed low 32 bits `0xfad99e78`. Place the
result at a = 9 + 13n, low bit first. Use the period-143 Flare
exterior to the west, with phase 47 at a, and zeros to the east.
The installation records the initial FIFO. It does not run the
program. Distinct FIFO states have distinct physical installations.
Binary tapes that differ only in irrelevant runs of zeros can give
the same FIFO.

## Reading a moving launch

After k FIFO pops the assigned age is

    2^(3k) × (5 + 2V).

Physical time is the age minus the initial age. Each live pop
[advances the age](../../../Rule30/FlareBobbin.lean) by a strictly positive
amount. The [moving parser](../../../Rule30/FlareBobbinParser.lean) locates
the unique state on a finite band using its dyadic clock. It has
one possible duration if the FIFO is live and none if empty.
[Bobbin.halt](../../../Rule30/FlareBobbinRun.lean) relates the terminal
reachable visit to the original tag system's exhaustion for every
input. A FIFO pop can skip several ordinary tag commands.

At such a visit, put j = 3k+1. Read the actual two cells at
`tap(j)+t` and `tap(j+1)+t`. Compare them with the same taps on
the reference of age `5 × 2^(3k)` modulo `2^(3k+3)`. A tap of
rank j is the rightmost change after advancing the initial row
by 2^j ticks in the east-moving frame.

The lower j binary digits of the two ages already agree. Matching
the two taps is equivalent to matching two more digits. That happens
exactly when V is divisible by four. [Bobbin.emptyAt](../../../Rule30/FlareBobbinTaps.lean)
proves this is equivalent to absence of ones, for every write position.
The test needs an external launch schedule, moving addresses and
reference values. The physical alarm needs only site 2 on successive
ticks.

## A receiver common to all inputs

The lowest 30 cells of every installation form a fixed prefix.
Even if the eastern neighbor is allowed to change arbitrarily
at every tick, [Socket.build](../../../Rule30/FlareBobbinEntrance.lean)
proves that all continuations reach the next resting entrance by
tick 29. It checks the whole western half-line. The independent
forward check has 32 possible 30-cell windows left at tick 29, all
agreeing on the first 22 cells. From there the [Rise theorem](../../compass_queue/flare_resend_rise/README.md)
characterizes further extension, opening and the return to site 2.

## Replay

```sh
python3 -m research flare_bobbin 0
python3 -m research flare_bobbin 1
python3 -m research flare_bobbin --raw 01000 --through 450
python3 -m unittest discover -s tests -p test_flare_bobbin.py
lake build Rule30.FlareBobbinLoad
```

With no `--raw` flag, each input bit selects X or Y and one final
zero is appended. The replay computes the FIFO dates externally,
then samples the actual moving sites and the stationary detector
independently. It stops checking new visits at the specified
horizon. Absence of a break by that time alone says nothing about
later times.
