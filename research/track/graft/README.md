# Generations, causal reuse and a stationary alarm

The fixed eight-rule program here uses payload `01`. Choose any depth
`d ≥ 0`, put `N = 2^d`, and supply the literal letters

```
a₀ b a₁ b ... a_(N−1) b
```

Every even letter is independent. All odd letters have one common
value. The same row constructor acts on both values. A change in one
letter, even outside this family, changes only the two physical cells
encoding that letter.

The row runs under ordinary Rule 30. No step receives a computed phase,
queue, halt bit or later correction. A single fixed 201-cell spatial word
on sites −131 through 69 is tested on every raw tick.

* For `b = 0`, the detector fires once, at `H = 387 + 168d`. This is the
  first measured empty tape. The source's first empty command is
  `80N + 8·ones − 20`, where `ones` counts all ones in the literal letters.
* For `b = 1`, the source repeatedly regenerates `(01)^N`. The detector
  stays silent forever, including after the end of the array's certified
  generation history.
* For both inputs the physical records give every full tape from
  generation zero through generation `2d + 4`. Two generations make
  one substitution turn. The number of verified turns has no common
  bound as the input size increases.

This is a restricted parallel evaluation. The layout preallocates space
and puts erasure waves on dates fixed by size and pair index. The family
has a simple source halt criterion. There is no proof of unlimited
queue space in a single orbit or of the universal program on arbitrary
input. The stationary detector has an all-time proof. The generation
correspondence has a finite, explicitly stated horizon.

## Replay

From the repository root, run

```sh
python -m research.track.graft.track_graft 00101000 --cut 2
python -m research.track.graft.track_graft 01111101 --links 0 1
python -m research.track.graft.track_graft 0010100001111101 --mixed 2
python -m unittest discover -s tests/python/track -p 'test_track_graft.py' -v
lake build Rule30.TrackGraftFinal
```

The Python code samples the raw cells before it calls the reference
cyclic-tag program. A comparison checks whole tapes and the output
of every original pair separately. It also scans the detector through
`H + 1010` on the mounted family by default. Use `--extra` to change
the additional time and `--backend python` to select the Python
light-cone implementation. The finite scan is a replay check. The
claim about all raw times follows from the Lean proof.

For four pairs, both rows start at −74,943 with a finite part of
106,224 cells. The free letters are `0110`. The table shows the
number of commands already consumed and the remaining bit count.

| Tick | `00101000` commands | Bits | `01111101` commands | Bits |
| ---: | ---: | ---: | ---: | ---: |
| 51  | 0   | 64  | 0   | 64  |
| 135 | 64  | 112 | 64  | 144 |
| 219 | 176 | 32  | 208 | 64  |
| 303 | 208 | 48  | 272 | 128 |
| 387 | 256 | 16  | 400 | 64  |
| 471 | 272 | 24  | 464 | 128 |
| 555 | 296 | 8   | 592 | 64  |
| 639 | 304 | 12  | 656 | 128 |
| 723 | 316 | 0   | 784 | 64  |

On the low row the last six high readings, starting at tick 219,
are `111111`. In a separate comparison flip the cell at site 507
immediately after sampling tick 219. The same six readings become
`100000` and the alarm disappears. The final generation before the
alarm has its sole active command at site 87 on tick 639. Removing
just that one high also suppresses the alarm.

On the high row, pair zero's measured 1 at site 5307 on tick 219
produces two Y highs at sites 5223 and 5226 on tick 303. Cutting
those Y highs in separate runs removes the two X highs at sites 5139
and 5185 on tick 387. A generated zero symbol is itself used as input.
Its high at site 5353 on tick 219 causes the Y high at 5361 on tick
303. These are individual one-bit interventions. No such edit is
applied in either operating run.

## Source and physical slots

The source starts with the ordinary eight-bit letter code at phase
four. X0 and X1 have their high at offset 0 or 1. Y0 has length 12
and a high at 2. Y1 has length 20 and highs at 2 and 11. The table
below is in source phase order. The phase-one entry is an eight-bit
record with a high at 3 followed by four zeros.

| Phase | Word appended on a 1 |
| ---: | --- |
| 0 | Y0 |
| 1 | `000100000000` |
| 2 | X0 |
| 3 | X1 |
| 4 | Y0 |
| 5 | Y1 |
| 6, 7 | empty |

Starting from phase four is a restriction of the physical statement.
The same source state is reachable from phase zero by inserting one
zero between consecutive letters, encoding that word and consuming
two generations. The physical array starts after this prelude.

An X pass emits Y records. In the Y pass a pair's first letter makes
no write. A second letter 0 emits a single X0. A second letter 1
emits X0 and X1. Each even-length return preserves the phase. Hence
the low group goes from `N` pairs to `N` zeros, then halves until a
single zero produces an empty tape. The high group returns to the
same `N` pairs after its first substitution. Tracking every prefix of
the physical array proves the source order of the children, even
where all neighboring records are equal.

For the mounted word use layout depth `D = d+1`. Write
`C(j) = 51 + 84j`, `H = C(2D+2)` and `W = 2H + 155`. Each input pair
owns five lanes of width W. Swap slot 0 with slot
`5·(2^(D−1)−1) + 2` to expose the final low rail at the western edge.
The nominal origin of a physical slot s is `z = Ws + H`. At time t
a contact of offset r lies at `z+r−t`.

| Lane | Initial origin bit | Function |
| ---: | --- | --- |
| 0 | complement of a | initial X0 and its Y0 |
| 1 | a | initial X1 and its Y1 |
| 2 | complement of b | low branch and its successive zero children |
| 3 | b | isolated high supplying the regenerated 01 |
| 4 | zero | distinct padding cells |

The raw inlets at tick zero already contain the sixteen tape bits per
pair, including twelve blank positions. At later boundaries all X
and Y records use different cells within their respective banks.
Each bank is sampled simultaneously. An absent record has only zeros.
Collecting the occupied records is a mathematical description of the
observed tape. It has no role in launching, moving or erasing any bit.

The first two lanes release their deletion waves at `C(1)`. For
pair index i starting at zero the low lane uses
`h = 1 + min(D, v₂(i+1))`, where v₂ counts factors of two. Its release
is at `C(2h+1)`. The surviving low records therefore occupy exactly
the correct aligned slots when the tape halves.

The isolated high in lane 3 needs no deletion wave. Its contact at
offset zero generates highs at offsets 3 and 0 on the next Y pass.
These feed the next X0 and X1 at offsets 46 and 0. The generated
X0 drives Y0 at offset 138. The X0 and Y0 contacts are initially
low at ticks 51 and 135. They first become high at ticks 219 and
303. The 139-cell prefix in the translated frame enters a two-cycle,
and the one-bit tests follow from four checked prefix values.

## Why the stationary alarm works

The last low rail has physical origin H. Put `T = H−84`. When the
source is headed for exhaustion, its high at each generation j is
at site `H+3−C(j)`, culminating at site 87. On tick T the erasure
pulse reaches site 68. The collision clears the record at H and
leaves a high at site 69 precisely on the low branch.

The western exterior is prepared independently of the input bits.
At T it gives a right-moving register at −130, a blank gap, and
the common erasure pulse. It agrees with the unmodified low-lane
preparation over the whole array. An inverse recurrence builds this
exterior, with a proof that a fixed 101-bit left period suffices.
The right exterior is blank.

Three tests rule out all incorrect firing times. Site 69 is low before
T. Site −16 stays low from T until H. At H a specific eleven-bit
word appears on sites −131 through −121. The advancing western
register forbids that word at those sites at every later tick,
independently of the eastern row. The one fixed 201-cell pattern
includes all three tests and the collision output. No time or
schedule is passed to the detector.

For every positive input, changing the high at **any** of the
`2d+4` preceding generation boundaries destroys all remaining highs
on the distinguished carrier and prevents the stationary pattern at
every later time. After a cut, one further generation places the
damaged 70-cell prefix on a two-cycle. Neither damaged prefix can
produce the collision high. The earlier time exclusions and the
western marker are unaffected.

## Scope checks

The finite-array mode `--mixed D` admits any concatenation of groups
of `2^D` pairs. Each group may choose its own odd letter. The
ordinary finite row with blank tails realizes the first `D+1`
turns and the per-pair writes. For the mixed example above, the
successive tape lengths are 128, 256, 96, 176, 80, 152 and 72.
This mode makes no alarm claim.

The common odd letter is essential to the mounted result. The
constructor also accepts arbitrary complete pairs. The source on
`0001` is empty at command 196, yet the mounted detector never
reports. On `00000100`, the source reaches the live fixed point
`01` at command 336, yet the detector fires once at tick 723.
Both failures are proved, and both are replayed in the test suite.

## Proof map

All names below are in `Rule30.TrackGraft`. Import
`Rule30.TrackGraftFinal` for the complete chain.

| Statement | Lean results |
| --- | --- |
| Literal input, geometry and public encoding | `inlet`, `templates`, `disjoint`, `separate`, `Group.raw`, `material` |
| Finite mixed groups | `generations`, `delivered`, `physical`, `handoff`, `low_effect` |
| Mounted records and registered writes | `Group.writes`, `Group.literal_command`, `Group.contact`, `Group.repeat` |
| Stationary guard and timing | `retired`, `Stage.exact`, `Portal.criterion`, `western`, `left_period` |
| Long-range intervention | `Group.cut`, `Portal.remaining`, `Portal.no_report` |
| Source and boundary dates | `accessible`, `Group.alive`, `Group.date`, `Group.exhausted` |
| Main equivalences | `Group.realized`, `Group.correct`, `Group.stationary` |
| Counterexamples | `missed`, `unwanted` |
