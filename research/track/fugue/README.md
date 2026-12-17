# Repeated physical contacts for two eight-letter tag blocks

A single unedited Rule 30 run reproduces the **complete X and Y tapes
at every generation** on a restricted infinite family of inputs.
Every turn takes 954 ticks. Each live Y command has a physical effect
on its own child in a one-site intervention test. A fixed 219-cell
detector fires exactly once on the terminating control and stays quiet
forever on the live family.

The restriction matters. The allowed live tapes have period two in the
source and the raw field has period twelve in translated coordinates.
A turn expands the tape and contracts it back to its original size.
The construction has no growing queue, no general erasure test and no
universal simulation claim. The example at the end shows a halting
input on which the detector stays silent.

The Lean entry point is [TrackFugueFinal](../../../Rule30/TrackFugueFinal.lean).
All theorem names below are in `Rule30.TrackFugue`.

## Which computations occur

The eight appendants are the ordinary compilation of
`Track.machine [true,false,true]`. A source letter 0 or 1 is the X word
`10000000` or `01000000`. The initial phase is **4** with phases numbered
from zero. Phase 4 on a high emits `001000000000`. Phase 5 on a high
emits `0001000000100000000100000000`. Call these two groups Y0 and Y1.
On the return pass phases 2 and 3 emit X0 and X1 respectively. Phases
6 and 7 emit nothing. Every zero command simply advances the phase.

Take any nonempty concatenation of `01011010` and `10110100`. Adjacent
blocks can be chosen independently. Each block has four zeroes and four
ones. Every Y group has length 4 modulo 8, so only odd letter indices
contribute on the return pass. Each active group appends one or three
letters to the new X tape.

| Initial letters | Odd indices | Four appends in order | Next letters |
|---|---|---|---|
| `01011010` | `1100` | `101`, `101`, `0`, `0` | `10110100` |
| `10110100` | `0110` | `0`, `101`, `101`, `0` | `01011010` |

The live branch selection changes on every turn. The boundary phase
remains 4. Theorems `whole`, `at_X`, `at_Y` and `stops` prove this for
any number of blocks by induction on actual tag passes. For $m$ blocks
and $k\ge0$, `commands` identifies the following observations with the
literal one-command-at-a-time transition function.

| Rule 30 tick | Tag commands completed | Snapshot | Raw source bits |
|---|---|---|---|
| $954k$ | $224mk$ | X | $64m$ |
| $954k+145$ | $224mk+64m$ | Y | $160m$ |
| $954(k+1)$ | $224m(k+1)$ | next X | $64m$ |

Phase 4 is attainable. The source starting at phase zero on a nonempty
letter word with a single zero inserted between each adjacent pair reaches
the specified phase-4 input after two generations (`accessible`). The
physical statement starts at phase 4. The source prelude is separate.

## Where the data live

The input to `install` is the literal letter string, before X expansion.
The patch starts at site zero. Each letter selects a fixed 230-cell word.
The west and east periods each have length 230, independent of input.
In a complete group the physical order of the letter indices is
`0,4,6,2,1,5,3,7`. Incomplete groups keep their original order. Site 159
within each physical block initially equals that literal input bit.
`literal_tile` works even for eight independent bits outside the language.

The two data blocks and an east guard come from closed walks in a graph
of 12-bit temporal columns. A column follows one diagonal of slope $+1$.
Given the eastern pair $b,c$, the next column $a$ to the west must obey
$a_{t+1}=a_t\mathbin{\mathrm{xor}}(b_t\lor c_t)$ around a 12-cycle.
The two walks of widths 14 and 10 are listed in [the replay](track_fugue.py).
The shorter one shifts the phase by six. The chosen concatenations close
at width 230. The Lean proof uses the resulting bits directly.
`tick` checks all nine adjacent block pairs on all twelve phases.
`block` extends this to every bi-infinite arrangement and every tick.

The eight X contacts of a letter and its 28 Y contacts are offsets within
a group, translated $+1$ each tick. [TrackFugueLayout](../../../Rule30/TrackFugueLayout.lean)
lists the offsets. `separated` proves that all 64 X sites are distinct
and all 224 Y sites are distinct. A short Y word has sixteen extra raw
zeroes. The observations retain the first twelve bits when the fourth bit
is low and all 28 when it is high. No inspection feeds anything back into
the orbit. `from_Y` starts from the physical Y row alone and evolves it
809 more ordinary ticks to obtain the next complete X tape.

## What the intervention tests establish

To test a route, take the actual row at a specified tick, invert one
high, and let the altered row evolve by Rule 30. Each test starts again
from the ordinary run. All statements quantify over arbitrary surrounding
blocks, all choices of the tested block and all turns.

1. `fanout` changes the single hot site in one X word. All of the
   corresponding one or three high sites in Y are then low at tick +145.
   Across eight separate experiments this covers sixteen Y highs per block.
2. `literal_order` and `location` identify the eight Y highs with nonempty
   appendants by their exact command offsets. The offsets refer to the
   ordinary tag tape, accounting for the variable lengths of earlier
   groups. `feedback` changes one such high in the unedited Y snapshot.
   At least one of the two meaningful rails of its assigned X child
   differs 809 ticks later. `chain` combines the two comparisons.
3. `alive` and `distinct` compare ordinary legal inputs. Six positions
   per group alternate on the X one-rail and the middle-record Y contact
   on every turn. The latter is padding in the short case. At each
   checkpoint, the two choices of that input block give opposite bits
   there. `persists` proves that a single perturbation on a diagonal
   changes that diagonal forever.

For example, on `01011010` the X high at site 1079 controls Y highs at
sites 1223, 1224 and 1222 at tick 145. Removing the first Y high changes
site 1329 in child zero at tick 954. Removing the second changes both
1995 and 2033 in child one. Removing the third changes 1765 in child two.

The contact tests prove sensitivity. An altered word can be invalid and
other positions can also change. No experiment treats an altered row as
another valid source configuration. In fact replacing a whole 230-cell
input template changes only its own translated block at all future times
(`local_change`). The legal-input restriction is essential for the
identification with the tag dynamics.

[TrackFugueRefresh](../../../Rule30/TrackFugueRefresh.lean) explains the
finite comparison proof. Twelve Rule 30 steps on 1,840 known cells
certify the first 1,816 translated cells. All edited contacts are in
this range, so the eastern 24 cells agree with the original periodic
orbit by the rightmost-difference theorem. This proves which bits are
there. It makes no physical replacements. Repeating this argument
reduces every test to a packed integer check in Lean's kernel.

## A stationary detector and its limit

The extra allowed input is the one-letter word `1`. It shares the entire
first 230 cells and the western tail with every live input beginning
`10110100`. The literal source writes its Y1 at command 8 and first
exhausts at command 36. `tapes` proves that the physical X1 on tick zero
and Y1 on tick 145 are followed by a blank eight-site X word at tick 954.
The correspondence for this input ends there.

The fixed detector tests sites **1113 through 1331** inclusive on every
raw tick. It needs neither a clock nor the moving tape observations.
Its first and 217th sites are the two meaningful X rails at the terminal
snapshot. The last 30 cells alone, `100001000111000000010001110001`,
exclude every live input at every tick. The full marker tests the other
rail as well. Removing the actual high at tick zero, site 159, or at tick
145, site 304, flips the first detector bit at tick 954 and leaves the
other 218 unchanged (`interrupt` and `dependence`).

`exact_times` proves that the detector fires exactly at 954 on the
positive control and never on the live family. It distinguishes a
singleton from the larger allowed inputs. `arbitrary_silence` shows it
is silent on every input of at least seven letters. In particular
`00000000` halts at command 300 after four full turns yet gives no report (`limit`).
Repeated contacts on this restricted language leave open the general
problem of moving independently generated symbols into an expanding
queue and observing its exhaustion.

## Reproduction

Run at the repository root with the standard Python environment. The
Python backend uses exact finite cones with both periodic tails.

```sh
python -m research.track.fugue.track_fugue 01011010 --contacts --backend python
python -m research.track.fugue.track_fugue 0101101010110100 --rounds 6 --backend python
python -m research.track.fugue.track_fugue 1 --contacts --tapes --backend python
python -m unittest discover -s tests/python/track -p test_track_fugue.py -v
lake build Rule30.TrackFugueFinal
```

The tests compare all 36 packed phase words with the Lean data, check
each pair of adjacent templates, replay both background phases, and
compare against the literal eight-appendant transition function. An
optional `orbit_fast` binary adds a second backend check.
