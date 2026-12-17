# The second generated copy breaks the stationary clock

Watch **0010 at sites −3 through 0** on every tick. On the small
copy sender, the original high and the first two generated highs
reach their real Queue taps on ticks **0, 98 and 882**. The clock
continues to poll. Changing the high at 882 alone prevents every
report. The two normal initial rows differ only at the input bit.

The first generated high matters too. One of its downstream effects
is a high at tick 869, just thirteen ticks before the next launch.
Removing that effect leaves the next launch valid and delays the
stationary report by three cycles. The second high remains decisive.

A separate construction uses the actual [Siren](../../compass/siren/README.md)
compiler on one fixed program. It can ignore arbitrarily many
recycled 0110 flags before accepting a later one. The negative
companion keeps writing ordinary data forever.

## A complete small run

Use the one-rule cyclic tag program that appends 1 on a one.
Its only phase is marked. Start with one bit. With a zero it drains
at tick 6. With a one every new symbol is again a marked one. The
[raw Queue](../../compass_queue/overview/README.md) implementation uses period 2, reads
its one-bit table directly and has rank 7 × 8ⁱ at command i on
the positive. A moving reader verifies the commands. The station
receives no information from that reader.

Set A = 39,373 + 533n for any n ≥ 0. With n = 0 the moving
tap measurements and the two stationary outcomes are as follows.

| Tick | Site | Role | Positive | Negative |
| ---: | ---: | --- | ---: | ---: |
| 0 | 39,393 | Input, tap 1 | 1 | 0 |
| 98 | 39,486 | First generated head on the positive, tap 4 | 1 | 1 |
| 869 | 40,217 | Downstream cell | 1 | 1 |
| 882 | 40,255 | Second generated head on the positive, tap 7 | 1 | 0 |
| 127,469 | 0 | Expected high of the station | 0 | 1 |

The 98-tick high on the negative is a real example of a false
candidate. The Queue does not parse the singleton at address 3
there. The fixed detector remains silent forever. On both boards
the local receiver is armed again every thirteen ticks until
the first loss or forever. On *each* earlier poll, changing either
site 2 or site 4 alone would produce a loss four ticks later.

The following interventions use separate copies of the positive
run. In each row every subsequent update is ordinary Rule 30 except
for any explicitly listed second edit. Add 533n to the edit sites
and 1677n to every finite report time. The receiver stays at 0.

| Cells flipped, shown as tick and site for n = 0 | First 0010 |
| --- | ---: |
| None | 127,469 |
| 0 at 39,393, giving the normal negative | Never |
| 98 at 39,486 | 124,596 |
| 882 at 40,255 | Never |
| 869 at 40,217 | 127,508 |
| 869 at 40,217 and 882 at 40,255 | Never |

A flip on either generated head removes every one-head parse
at that instant. The edit at 98 destroys a real launch. Its
earlier report shows a timing effect. It does not establish
that the edited trajectory is another legal source execution.

The 869 experiment is different. The cell is high on the true
trajectory and low after the 98 edit. Lowering only this one
downstream cell at 869 keeps every ray above A−25 unchanged.
The moving band for the next complete singleton extends down
to tap 12 at A−12. The original calibrated parser still verifies
the singleton at address 6 at tick 882. Tap 7 is still high.
Suppressing that tap on this altered history keeps the station
quiet forever. This tests loss of one physical consequence of the
first generated head. It makes no claim that every trace of the
earlier symbol was erased.

## The small installation and proof

The common patch starts at 534 + 533n and spans 38,866 sites.
To its west is the phase-eight period-533 Canal field, and to
its east are zeros. The last 2,226 bits are a fixed reference
including 0x5166584 at A, least significant bit first. A 916-tick
inverse prepares the preceding 36,640 bits once. For zero input,
clear A+20. This is the only data-dependent change.

The Lean check uses the reference integer in
[Compact](../../../Rule30/CompassBellApertureSevenSoundPortRivetRepriseCompact.lean).
The Python replay reconstructs it from the [Pin](../rivet_pin/README.md)
panel. At tick 916 an exact forward computation of those 2,226
bits gives the upper word. The known western field is independent
of all listed interventions. At the indicated number k of intervals
west of 41(981+13n), the following certificates apply.

| Run | k | Ticks after 916 | Outcome |
| --- | ---: | ---: | --- |
| Positive | 0 | 3 | Packet 0xadb |
| Negative | 26 | 135 | Lock 0x45c |
| First head edit | 23 | 97 | Packet 0xadb |
| Second head edit | 0 | 5 | Lock 0x45c |
| Downstream edit | 1 | 171 | Packet 0xadb |
| Downstream and second head edits | 2 | 367 | Lock 0x45c |

Each packet advances west by 41 sites every 129 ticks. The
station loses its high one tick after the packet arrives. A
lock precludes any arrival forever. The proof covers every
tick, both before and after the comparison row.

## Arbitrarily many missed Siren flags

Take the three-entry source (ε, 010, ε), marking a one at phase 0.
For any binary word w, prefix each bit by 00 and then append b10.
The prefix commands have no output. The control bit b gives
the first mark exactly when high, at command 3 times the length
of w. A low leaves the ordinary 010 cycle perpetually writing.
Use the actual twelve-entry Siren table. The header contains
forty literal bits. Its moving period is 2⁴⁰.

Write F for 0110 and U for the Siren encoding of 010. Number pops
relative to the end of the prefix, which takes 12 times the length
of w compiled pops. With a high control the sequence includes

| Pops | Tape |
| ---: | --- |
| 12 | F U |
| 13 | 110 U |
| 16 | U F F |
| 28 | F F |
| 28 + 4k | F repeated k+2 times |
| 29 + 4k | 110 followed by k+1 copies of F |

The ordinary U between the isolated flag and its offspring drains
without producing any symbols. Every later flag descends from the
first one. A low control gives U again at every multiple of twelve
pops after the prefix. Even at intermediate commands it never
contains 11.

For any k ≥ 0 the single installed receiver can miss the isolated
flag and the first k recycled flags, then receive the live head at
pop i = 12 length(w) + 29 + 4k. Both inputs use the same location,
calibration and strobe count. Set j = 3i and let E be the entry
rank of the high variant. Let R be the rank of the last row in
the table at j. The aperture time is D = 2⁴⁰(R−E). The upper
clock remains valid through every command, including future
ones. On the high branch the first 0010 is at
6101 + 130D + 1677n, and the first vertical 00100 at −11 ends
nineteen ticks later. Flipping just the real occupied tap at D
suppresses both forever. On the low branch both are absent
forever, and the corresponding one-site edit activates them.

Successive recycled heads advance by three ticks modulo thirteen.
Every block of thirteen retries covers all local phases. In each
complete block before the chosen ordinal there is even a live 11
launch on the exact tick of a sensitive, low, rearming station
poll. Earlier launches in the same phase as the accepted one
can be missed.

The two initial ranks differ by G = 2^(36 length(w)+1).
On a reference header the bit f at tap j+1 toggles after
2^(j+1) strobes. Starting at zero, the sequence f(0), f(G),
f(2G), … reaches one by that time. Choose the last low to high
step before this endpoint, say f(a) = 0 and f(a+G) = 1.
The common phase shift is 2ʲ + a + G. At a one-headed launch
R + 2ʲ is a multiple of the full tap period. The high orbit
therefore supplies one, and the companion G strobes earlier
supplies zero. Pin admits the actual bit while leaving the
higher moving half-line intact.

**Scope.** Siren's preparation chooses k and fits the lower
boundary using the corresponding entry data. The fitted cells
can depend on that data. Earlier flags are real launches while
the receiver remains armed. There is one prepared transmission
opportunity in this construction. The proofs do not show repeated
arrivals of complete packets at the western station or automatic
selection of the next copy after arbitrary delivery failure. The
small one-bit installation has fixed source size and fixed launch
dates. Neither result gives general intrinsic tag halting.

## Verification

Import `Rule30.CompassBellApertureSevenSoundPortRivetRepriseWitness`.
The namespace is
`Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet.Reprise`.
See `copies`, `command`, `full`, `recur`, `sender`, `veto`, `packet`,
`waiting`, `accepts`, `exact`, and in `Compact` see `direct`, `contacts`,
`command`, `firstRetry`, `nextRetry`, `rearmed`, `downstream`,
`preserved`, `delayed`, `blocked` and `sound`.

The first Python command checks Siren source evolution and ranks,
plus the six small upper-word certificates. The second independently
constructs the full small boards and runs all six exact Rule 30
light cones. It uses no native extension. The very large Siren
installations have no full numerical replay.

```sh
python -m research compass_bell_aperture_seven_sound_rivet_reprise --prefix 010 --ordinal 13
python -m research compass_bell_aperture_seven_sound_rivet_reprise --raw all
python -m unittest discover -s tests -p '*rivet_reprise.py'
lake build Rule30.CompassBellApertureSevenSoundPortRivetRepriseWitness
```
