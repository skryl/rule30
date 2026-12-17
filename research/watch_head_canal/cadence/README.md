# Generated first marks after arbitrarily many active appends

`Rule30.WatchHeadCanalCadenceAlarm` collects the results in
`Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Cadence`.

The cyclic program is fixed. Its seven appendants in order are
`10`, `0010000`, `1`, three empty words, and seventeen zeros.
Phase six is marked. Let T be `0010000`. The domain is exactly
the tapes `abc000` followed by k copies of T, for arbitrary bits
a, b and c and any natural k. Write N for the initial length
`6+7k`. Command indices start at zero.

| Triple | First marked command | Earlier nonempty appends |
| --- | ---: | ---: |
| 1bc | N | k+1+b+c |
| 001 | N | k+1 |
| 011 | N+7 | k+3 |
| 000, 010 | none | unbounded if k+b is positive |

The mechanism is easy to check by hand. Each copy of T enters
phase six with a zero. Its one enters phase one and writes another
T. Once all original symbols have gone, the queue holds the
contributions of a, b and c, in order, followed by k copies of T.
On 011 the intervening T consumes a full additional turn and
appends a fresh T before the marked one reaches the head. On
negative inputs only copies of T remain. Any nonempty such queue
is productive and unmarked forever. The empty remainder on 000
with k zero simply stays empty.

## Initial row and alarm

There is a single encoding. Its separation is
`n = 13 × 2^(63+42k)`, determined by tape length alone. The
rightmost one is at `41n+81`, so k is recoverable from the row.
Relative to `41n` only cells 62, 53 and 48 vary at fixed k.
They contain a, b and c and are exactly the first three data taps.
`injective` proves that all supported tapes give distinct rows.
The upper launch word comes from one seed for all k and all triples.
At tick 31 in the moving frame, the seven raw appendant fields
start at relative cell 72.

The stationary 01 detector at absolute sites 0 and 1 is inspected
every ordinary tick. `firstMark` proves its first occurrence at
`180+129n` strictly inside the first marked command, including the
extra turn on 011. Each earlier command has a genuine raw move
and fails its mark test. `exact` and `reports` relate the physical
output to both the source and its passive Queue observer.
`busyNegative` gives arbitrarily many productive turns while
the detector stays silent forever.

## Scope and checks

The moving observer uses a supplied launch age, the fixed list of
field lengths and a ring count encoded by position. Repeated T
blocks enter the initial Queue through the launch age. Only the
first three data bits have independent literal inputs.
The local decision occurs at tick 180, before the
first generated mark. The time spent crossing the western medium
places receipt inside that command. This establishes the timing
and the agreement of the outcome. It does not establish a reaction
to the generated head itself.

Run `python -m research watch_head_canal_cadence 1` to check the eight
one-ring histories. The argument chooses k. The script replays
the local Rule 30 decision, checks the raw table and simulates the
source with exact integer arrival bounds. The long transmission
uses the proved propagation law. It is too large to replay directly.
