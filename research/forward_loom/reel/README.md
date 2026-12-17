# Reel and its stationary read head

[Compare two fixed read heads](https://rule30.computer/#circuits?demo=growth&mode=reel&t=442) ·
[Find the end record](https://rule30.computer/#circuits?demo=growth&mode=reel&t=2210)

Reel makes a FIFO out of compatible 26-cell clock strips. A fixed head
sees arbitrary letters in order, one every 442 ordinary Rule 30 ticks.
An end token gives a fixed 34-cell alarm exactly once, including on empty
input. The queue starts loaded. Autonomous appending in this exact format
has a sharp obstruction.

## One word, four readings

Tile `j` covers sites `26j−25 … 26j`. Its low-site-first packed value
at installation is `0x13dee0b | (label[j] << 25)`. These are the two
HiddenTile clocks at phase one. They differ only at site `26j`.
The clocks close in 17 ticks in the frame moving to the right by one
site per tick. Thus 17 tiles make a 442-site block that recurs one
block farther east after 442 ticks.

For `j = 17k + lane`, with `0 ≤ lane < 17`, set the labels as follows.

| Lane | Label |
|---|---|
| 0 | Payload of record `−k` |
| 16 | Flag of record `−k−1` |
| 6 | 1 |
| 12 | 0 |
| Other 13 lanes | Arbitrary, zero in the standard encoding |

For a word of length `n`, records `0 … n−1` are letters, record `n`
is end, and every other record is blank. Both exteriors have a fixed
442-site period. Input words of equal length differ at exactly the raw
payload cells `−442i` of the differing letters.

| Record | Flag at −26 | Payload at 0 |
|---|---|---|
| Blank | 0 | 0 |
| End | 0 | 1 |
| Letter 0 | 1 | 0 |
| Letter 1 | 1 | 1 |

At sites 1 through 7, the spatial word `1101000` occurs exactly at
ticks `442k`. A kernel-checked test covers all 442 offsets and both
tile labels on either side of a possible boundary. At a return tick,
the flag, the 26 cells of the payload tile and this key form a literal
34-cell pattern on sites −26 through 7. Each record has its own detector.
The detector itself needs no external clock or record counter. The
same head translated by `442p` reads record `k−p` at tick `442k`.

## What the ordinary dynamics can write

Every block on the entire row translates intact. This also constrains
attempts to start with an incompatible control region and restore a
complete strip queue after a collision. In every time phase, each
of the two clocks contains the spatial triple `010`. The triple forces
a predecessor cell to one and fixes the rest of the predecessor to
its west. The strips supply these triples arbitrarily far east at
every step. The past of a complete return is therefore unique.

In particular, if **any** initial row enters a complete Reel row
after `442k` ticks, every cell `i` of the result already had that value
at `i−442k` initially. A fresh end flag could not turn into the live flag
needed for a new letter. For a finite eastern cutoff a related inverse
estimate loses at most 52 sites per earlier tick. This leaves room for
a writer with a different output format, or one that keeps a disturbed
region somewhere beyond the useful read head.

An external edit at a return tick can replace a record, changing just
one cell to complement a data bit. Every later fixed station reads the
changed item in order. Externally replacing the end and installing the
next end can load any appendant. These interventions are diagnostic.
The proved cyclic tag certificate for the table with sole empty
appendant uses none of them. It detects physical exhaustion of that
draining queue. It does not implement generated appendants or settle
universality.

## Replay and Lean entry points

```sh
python -m research forward_loom_reel 10110 --stations 2
python -m research forward_loom_reel 10110 --stations 2 --flip 1
```

The replay packs the complete finite dependence cone, runs each
ordinary tick and checks both the seven-cell key and 34-cell
patterns. It prints letters, `#` for end and `.` for blank.

Import `Rule30.ForwardLoomReelResult` and use the namespace
`Rule30.ForwardLoom.Reel`.

| Theorem or definition | Guarantee |
|---|---|
| `raw`, `encoded` | Direct input positions and fixed periodic exteriors |
| `allPorts`, `fifo` | Exact per-tick reads and full queue states |
| `certificate`, `halting` | End alarm for the draining tag table |
| `Has.changed`, `Has.replayed` | Single-site interventions and subsequent reads |
| `State.feed` | External appendant loading |
| `frozen`, `rewind`, `reenter` | All-phase translation and the inverse obstruction |
| `State.original`, `State.noAppend`, `State.exclusive` | A complete queue return can only discard records |
