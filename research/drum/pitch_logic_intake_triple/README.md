# Three independent receipts on one Rule 30 orbit

Set **+15, +54 and +92** to a, c and d on the initial row. All eight
assignments share every other initial cell and the same western
commands. From +6,943 to the east the continuation is arbitrary.
Ordinary Rule 30 delivers the three bits to three separate
[nine-way cards](../pitch_logic_nine/README.md). There are no writes after
initialization.

The first two cards each add their input into the rear lane by XOR.
The third card is a free choice. If its toggle is on, the rear lane
at the next door holds the parity of all three inputs.

| Event | Tick | Front site | Front | Rear site | Rear |
|---|---:|---:|---|---:|---|
| First card | 485 | −217 | a | −214 | 0 |
| Second card | 4,697 | −2,161 | c | −2,158 | a |
| Third card | 12,887 | −5,941 | d | −5,938 | a XOR c |
| Next door, toggle on | 14,993 | −6,913 | 0 | −6,910 | a XOR c XOR d |

## How the third bit arrives

The first 120 blocks use the [two-input program](../pitch_logic_intake/README.md).
The third initial bit is inside its eastern prefix. Consequently the
transfer to the second card is checked again on all eight inputs.
The first two cards are both `choose`, toggle on, side zero. Their
data and report samples retain the ordinary card meanings.

At tick 6,786 the second card has finished. The command boundary is
at −3,139. Changing only d leaves every cell west of the listed site
unchanged. At the site itself the two possible rows differ.

| (a,c) | Offset | First differing site | Reading |
|---|---:|---:|---|
| 00 | 1,471 | −1,668 | NOT d |
| 01 | 1,619 | −1,520 | d |
| 10 | 1,560 | −1,579 | NOT d |
| 11 | 1,472 | −1,667 | NOT d |

A common sequence of 468 commands then brings d into the front
lane and preserves the rear. These 156 blocks are quiet on every
pin and on both lamp samples in each six-block group. The first
transfer also stays quiet for its 54 blocks. The sample clock
starts at tick 17. Pin k is read at tick 17+39k, site −1−18k.
The data and report lamps are read eight ticks later at that same
site when k has residue 2 and 3 modulo 6 respectively.

The known eastern packet has width 6,950. There are 990 commands
before the third receipt. The elementary light-cone bound leaves
6,950 − 7 × 990 = 20 protected cells, enough for the next door.
The third card and the whole following command stream can be
chosen independently of the three bits. A periodic card stream
admits an ultimately periodic western stock.

The new construction gives three independent arrivals with unequal
gaps. It leaves open an unbounded supply of independent arrivals,
a fixed gap between them and a physical return from emitted data.

## Finding a common transfer

The search follows two neighboring right-moving diagonals. At date
t write P(t) for the cell at i+t and Q(t) for the cell at i+t+1.
Prepend one western bit b at i−1. The new diagonal C to their west
satisfies C(0) = b and

    C(t+1) = C(t) XOR (P(t) OR Q(t)).

The new pair is (C,P). Apply this rule to each command from its
highest bit to its lowest, then drop the first 13 time entries.
The search can compare candidate commands by when their diagonals
first distinguish two input rows. It also discards commands that
would light any monitored pin or lamp during the transfer.

Keeping the four `(d, a XOR c)` cases apart matters. A search
that only tracks the effect of d with a and c fixed can merge
two rows that must eventually give different results. The final
certificate checks the resulting path directly on all eight rows.

## All 256 three-input functions at one site

Read **site −725** on ticks 6,786 through 7,636. Over the eight
assignments every Boolean function of a, c and d occurs at least
once in this 851-tick column. Read sites −1,539 through −517 at
tick 6,994 for a simultaneous strip containing the same 256
functions. Both readouts are in the quiet interval after the second
card. Neither requires a change to the western program.

| Function | Tick at site −725 | Site at tick 6,994 |
|---|---:|---:|
| AND of all three bits | 6,798 | −1,459 |
| NAND of all three bits | 6,815 | −1,162 |
| Parity | 6,841 | −1,404 |
| Majority | 7,117 | −844 |

Each table uses bit 4a+2c+d for the assignment (a,c,d). A function
selects a time or a site before the inputs are chosen. The parity
in the rear lane at tick 14,993 is a separate observation. These
earlier readouts do not establish a causal return to that lane.

## Proof and replay

The namespace is `Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Triple`.

- [Route](../../../Rule30/DrumPitchLogicIntakeTripleRoute.lean) checks the
  468 commands. The [packed guard](../../../Rule30/DrumPitchLogicIntakeGuard.lean)
  evaluates 256 contexts of each command in separate bit lanes and
  proves that its result implies the standard command check.
- [Table](../../../Rule30/DrumPitchLogicIntakeTripleTable.lean) checks both
  transfers and the first difference after card two on every input.
- [Triple](../../../Rule30/DrumPitchLogicIntakeTriple.lean) proves the three
  independent initial sites, quiet transfers, physical observations,
  resulting parity, retained control stream and western periodicity.
- [Gates](../../../Rule30/DrumPitchLogicIntakeTripleGates.lean) gives
  `Gates.allTables` for both raw readouts and arbitrary later commands.

```sh
make orbit_fast
python -m research drum_pitch_logic_intake_triple
python -m research drum_pitch_logic_intake_triple --input 011 --backend scalar
python -m research drum_pitch_logic_intake_triple --tables
python -m research drum_pitch_logic_intake_triple --all
python -m unittest discover -s tests -p test_drum_pitch_logic_intake_triple.py -v
```

Each replay reads one raw light cone, including the initial sites,
all command windows, the first difference after card two, register
packets and the data and report samples. The optional exhaustive run
checks all 36 choices of the third card on all eight triples.
