# Three consecutive moving taps at one fixed detector

Import `Rule30.WatchHeadCanalDockResult`. The namespace is
`Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock`.

Run the two-phase table with appendants `0` and `1`. Mark phase one.
The physical detector is 011010111010000 on absolute sites 0
through 14. It is evaluated on every tick of ordinary Rule 30.

On the original tape `1a0b0c` with any n trailing zeros, the
first command appends a zero. Set T = 2 + 8 times 2^(18+3n).
Each candidate reached before or at the first success satisfies
the following facts, with commands numbered from zero.

| Letter | Command | Queue tap | Absolute site | Tick |
| --- | ---: | ---: | ---: | ---: |
| a | 1 | 4 | 0 | T |
| b | 3 | 10 | 0 | T + 432 |
| c | 5 | 16 | 0 | T + 28080 |

The actual tap carries the complement of the letter. A zero
gives 111010111010000 and allows the next trial. A one gives the
first occurrence of the detector at the start of the marked
command. No earlier tick fires. Three zeros give permanent
silence. The two-letter version `1a0b` uses the same detector and
offsets, with T = 2 + 8 times 2^(12+3n).

At fixed length and padding each letter toggles exactly one
initial site, the negative of its arrival time. All other cells
are shared. The mark time is independent of the current and
later letters. Flipping the cell anywhere along the actual
incoming tap ray reverses its decision and leaves all earlier
detector ticks quiet. Such interventions are diagnostics only.

## Checking the result

* `Two.reads` and `Three.reads` give the source equivalence, moving
  raw report, individual inspections, first occurrence and permanent
  silence. `Three.last` singles out the fifth command after two
  missed trials. `Inspection` lists the exact per-command assertions.
* `singleton` proves independent one-cell encoding. `during` proves
  the effect of a diagnostic at any tick up through the arrival.
  `Tune.position` uses the rightmost change of the actual clock,
  which certifies that the detector sees its addressed tap.
* `Deck.quiet` gives permanent negative safety. Before T, site 10
  is blank. The checked word covers the next 28080 ticks and the
  terminal state joins the closed safe set on the 533-site wall.
* `Three.added`, `Extends.preserve`, and `Covered.extend` give the
  induction step when prepending a new packed word. The 443-bit
  two-slot word is exactly the high suffix of the 28091-bit word.
  The larger check includes 131072 ordinary moving-frame steps
  split into kernel computations of at most 8192 steps each.

Run `python -m research watch_head_canal_dock 001 --ordinary`. The three
trials are at ticks 2097154, 2097586 and 2125234. Only the last
fires. The Python checker verifies dyadic returns and computes the
data by period reduction. It also directly simulates every tick
through the second contact on all four unpadded two-letter tapes.
The finite replay only needs sites at and above the lowest tap.
The Lean proof supplies the lower continuation for all time.

## Finding a new slot

The packed right-moving update is
`F(z) = z XOR ((z >> 1) OR (z >> 2))`. For a candidate at
index j, require `F^N(z) = z XOR 1` at its suffix, where N is
2^(6j+5). This forces tap 6j+4 to be its lowest site. Each pair
of intervening zero commands costs 432 times 64^j ordinary ticks
from candidate j to j+1.

Search downwards from a known suffix using temporal columns.
When the two nearest higher columns are A and B, the new column C
satisfies `C(t+1) = C(t) XOR (A(t) OR B(t))`. A single prefix XOR
gives all its entries up to the choice of C(0). The two choices are
complements. Over a common period the parity of A OR B decides
whether C returns or doubles. Track the current power of two and
double it when necessary. A branch fails if a column doubles past
N before the last site. Demand exactly that doubling on the last
site. As each column is added, one more stationary detector window
is known on the negative history. Reject premature matches and
force the final fifteen cells to have packed value 1495. This
search does not enter the proof. The certificate is checked by
direct evolution and exact bit operations in Lean.

## Scope

The result supports at most three independent trials and an
unbounded common delay. It gives a conditional extension step.
Existence of a suitable word for every further depth remains open.
The first enabled mark is on an original input symbol. The
moving Queue interpretation still uses a launch age and the
field lengths. The western patch is prepared by inversion for the
shared displacement and contains no answer-dependent timing.
