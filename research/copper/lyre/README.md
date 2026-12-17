# Generated 0110 heads on a moving rail

[Lean result](../../../Rule30/CopperLyreResult.lean) · [Replay](copper_lyre.py) · [Tests](../../../tests/python/copper/test_copper_lyre.py)

A fixed eight-rule cyclic tag program writes a flag, then the flag
writes two flags. In one ordinary Rule 30 execution the **whole
eight-bit head**, starting with `0110`, appears on a moving rail.
The first of its two children appears later on a second rail. Changing
one inner cell of the first head on a diagnostic copy replaces the
second head with the ordinary low record and prevents all reports.
The detector only watches **site 2 for two consecutive zeros** from
tick zero. Neither installation nor detection looks up a selected
command, the first high input, or its date.

This handles a special language. The presence of any high input bit
decides the outcome. The first active input pin launches a traveling
wave. The contacts are successive sections of that wave. The theorem
covers generated heads through the first flag of each covered pass.
It does not recover the entire tape or make a general Queue execution
launch the wave.

## The binary source

| Letter | Next eight bits | What consuming them appends |
| --- | --- | --- |
| Low | `00111110` | Low |
| High | `01000000` | Flag |
| Flag | `01101001` | Flag, flag |

The program has eight slots, numbered from zero. Slots 1 and 7 write
the flag, slot 3 writes the low letter, and all other appendants are
empty. Each slot consumes one bit and writes only for a one. A block
takes eight such commands. Clean input uses only low and high.
A marked head means the next aligned block is the flag. An empty input
has no marked head. This is a marked computation, and every nonempty
input keeps producing records.

Let the input length be n. When the first high is at index j, counted
from zero, the first marked head occurs after n+j blocks. Every original
bit has already left the queue. The first generated tape contains a low
for each original low and a flag for each high. Each later pass retains
the lows and doubles every flag. The first two flags in each such
generation are the two actual writes of the first flag of the preceding
generation. See [Program](../../../Rule30/CopperLyreProgram.lean),
[Copies](../../../Rule30/CopperLyreCopies.lean) and
[Generations](../../../Rule30/CopperLyreGenerations.lean).

## Physical interpretation

Use the [Drift Meet](../../compass_queue/flare_drift_meet/README.md) period-143
background and put the complement of each input bit b at
`597 + 858(D + b.index + 1)`. The padding D depends on length alone.
One changed letter toggles one initial cell.

For a head after i complete blocks, sample the eight cells starting at

    t = 572(i + 1) + 11
    x = 592 + 858q + 572(i + 1)

The rail q is constant within a pass. The short installation has D=2n.
Its two rails are q=n and q=0. From the beginning of each generated
pass through the first flag inclusive, each interval equals the next
eight bits of the real cyclic tag tape. With no high input every rail
shows low indefinitely. On an active run each rail shows low at **every**
earlier trial, including before the pass. These earlier physical lows
need not match unrelated heads belonging to other passes.

The first flag moves 286n cells west over 572n ticks to the first child.
The rail at q=0 has the same trajectory for every width. The first
station report ends at `1194 + 1716(D + j + 1)`. Every preceding
station bit agrees with the original eleven-tick clock. With no flag it
remains on that clock forever. See [Head](../../../Rule30/CopperLyreHead.lean),
[Relay](../../../Rule30/CopperLyreRelay.lean) and `Lyre.correct`.

## Many passes on one orbit

The longer installation uses D=n·2ⁿ. It covers n+1 generated passes
on one orbit. Write s for the total blocks consumed by the beginning of
a pass, counting from the initial input. The rail for that pass is q=D−s.
All flags carry the same `01101001` and all preceding matched lows
carry `00111110`. The report comes after all n+1 matched flags.

For input `011` this installation has D=24. Each pass starts with one
low before the first flag. The station first reports at tick 45,810.

| Blocks before first flag | Rail q | Tick | Leftmost cell |
| ---: | ---: | ---: | ---: |
| 4 | 21 | 2,871 | 21,470 |
| 7 | 18 | 4,587 | 20,612 |
| 12 | 13 | 7,447 | 19,182 |
| 21 | 4 | 12,595 | 16,608 |

The rails for later passes can depend on the source tape through s.
Their computation is part of the comparison proof and optional display.
Only the fixed site is used to detect. The number of matched passes
grows without bound over input widths. Each installation covers finitely
many, with exponential space in this longer version.

The [Tower](../../../Rule30/CopperLyreTower.lean) theorems `repeated` and
`cascade` prove that flipping just the first inner one of any covered
flag on a copy makes **every later covered flag read low** and restores
the stationary clock forever. The [earlier low
test](../../../Rule30/CopperLyreRelay.lean) goes the other way. Flipping the same
offset at an earlier low advances the alarm to that trial's own date.
Ordinary propagation requires no interventions.

## Verification

```sh
lake build Rule30.CopperLyreResult
python3 -m unittest discover -s tests -p test_copper_lyre.py
python3 -m research copper_lyre 011 --long --diagnostic
```

The Python replay measures the stationary trace before interpreting the
source. It checks finite time intervals. The all-time exclusions follow
from the Lean proofs.
