# Unison · two raw moving contacts for Bobbin

Bobbin's five fixed appendants are `(10000,00100,01000,0,00110)`.
The literal 21-bit table fits in a 256-tick returning header. All
X/Y records, with one trailing zero, use the **same** header.
The first contact gives the head bit on a live tape. Both contacts
are low exactly on an empty tape **at a genuine launch**.
A live orbit can also show the complete same moving row at a
different time. Reading the pair unconditionally is unsound.

## Which cell and which tick?

The original Queue clock advances one strobe every 256 ordinary
Rule 30 ticks. In the moving frame, site j at tick t means physical
site j+t. The seed is the 21 low bits of `0x181103` at sites 0
through 20 with zeros everywhere else. Begin the reference clock
one moving step later. Let J(r) be the rightmost site at which that
moving row changes after 2^r strobes.

For a tape w with bits indexed from zero define

```
body(w) = sum((4 + 2*w[i])*8^i)
E(w) = 1 + body(w)
age(k,w) = 8^k * E(w)
```

For the initial tape w and actual tape wₖ after k commands, sample
at tₖ = 256 × (age(k,wₖ) − E(w)). The two sites are
tₖ + J(3k+1) and tₖ + J(3k+2). After exhaustion take wₖ empty
at each subsequent k. Those are virtual observation dates. No
further source commands are executed. The Rule 30 orbit runs on
unchanged. The dates strictly increase, including the virtual ones.

| Tape at address k | First cell | Second cell |
| --- | --- | --- |
| Empty | 0 | 0 |
| Starts with 0 | 0 | 1 |
| Starts with 1 | 1 | unrestricted |

No polarity lookup is needed. The launch dates and moving
positions still require an external reader.

## A preset independent of the data

A tap of rank r complements after 2^r strobes, while every site
to its east repeats. Start the offset at zero. For r = 1 through
n, inspect tap r at the current offset plus 8^floor((r−1)/3).
If high, advance the offset by 2^r. Every earlier choice survives.
Write D(n) for the final offset. It is less than 2^(n+1).
These calibration steps depend only on the reference clock and n.

The finite installation is the moving row of the seed after
1 + 256 × (D(n) + E(w)) ticks. It is zero outside the interval
from minus twice that number through site 20. The construction
uses no source trace. Cost and size may be enormous.

## Exact quantifiers in Lean

* [Code](../../../Rule30/WatchHeadCanalUnisonCode.lean) proves the table
  above for **every** tail of either bit at an aligned, calibrated
  Queue address. [Dates](../../../Rule30/WatchHeadCanalUnisonDates.lean)
  connects these addresses to actual source tapes and all later
  empty observations.
* [Bobbin](../../../Rule30/WatchHeadCanalUnisonBobbin.lean) proves the
  256-tick raw header, finite installation and blank exteriors.
  For **every** X/Y word u and **every** preset n, on that one
  finite installation, `finiteTime` holds simultaneously at
  **every** k with 3k+1 < n. The tape is the concatenation of
  X = 01000 and Y = 00100 specified by u, then one zero.
* [Limit](../../../Rule30/WatchHeadCanalUnisonLimit.lean) proves pointwise
  stabilization of the presets. The limit is a computable row.
  Its **western periodicity is unknown**. On that one limit
  installation per u, [Result](../../../Rule30/WatchHeadCanalUnisonResult.lean)
  proves `all` at every k, with no horizon. If the tape empties at
  k, `copies` proves a positive reading at k+n for every n.
  `late` puts a report after any prescribed tick. Before k, every
  nonempty launch is silent. This does not exclude other ticks.

## Why the moving signal needs authentication

[Alias](../../../Rule30/WatchHeadCanalUnisonAlias.lean) proves an obstruction
for clocks whose input enters by time translation. For **any**
common Queue clock q, any program p, any tapes a and b, and k with
k ≥ length(b) and a empty after k commands, compare these times in
strobes after installation.

* On a, use the genuine kth date 8^k − E(a).
* On b, use 8^k − E(b), whether or not that is a command date.

Both observations are exactly q at strobe 8^k. The **entire
moving rows and their entire future** coincide. When b is still
live at k, the second time strictly precedes its true kth date.
This identity holds for every finite common preset and also
for the limit.

Concretely, XX followed by zero empties at command 23, and YY
followed by zero stays live forever. At **every** k ≥ 23 the live
example reproduces the empty example's moving observation. In
the 256-tick installation both time and physical position shift
by 939,552,768. The shift is divisible by 11. A phase-11 check
alone cannot reject it. A fixed spatial sensor, or a separately
anchored western control, is outside the identical-moving-row
argument. No all-tick halt detector is claimed here.

## Replay

```sh
make orbit_fast
python -m research watch_head_canal_unison 01
python -m unittest discover -s tests -p test_watch_head_canal_unison.py
lake build Rule30.WatchHeadCanalUnisonAlias
```

The first two observations for a single zero use the full native
light-cone runner. Longer examples use the exact clipped moving
rule and the proved periods of the two taps. The collision dates
are calculated symbolically.
