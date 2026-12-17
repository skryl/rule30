# A generated record changes later selections and a fixed Rule 30 alarm

Take the eight-rule cyclic tag program with payload `11`. On every
binary word of length `4m+1`, one ordinary Rule 30 orbit supplies three
complete streams of records. They agree bit for bit with the source
tapes at generation boundaries 4, 5 and 6. Each useful input letter
contributes either one or two records. The physical parity of the
running length selects the next records, at arbitrary distances from
the beginning.

For an unbounded family described below, the fixed four-site word
`0010` at sites −3 through 0 appears exactly when the source halts.
The detector checks every tick from the beginning. It needs no
knowledge of the input length, the group number or the phase.

**Scope.** This is a streamed computation for a particular payload.
The proof reads different groups at different dates. It does not show
that an entire generated tape is available in one row, or that the
universal program has an autonomous queue. The halting theorem uses
a restricted input family. For other words the alarm reports even
length of the expanded tape and may disagree with halting.

## The records and the source

Index the input from zero. Write each group as `a b d c`, followed by
one final letter after all the groups. The useful letters `d` form the
subsequence at indices `4i+2`. The first sweep of the
[eight-rule program](../../../Rule30/DoubleRelayBobbinTrackShape.lean)
keeps the even positions. The next selects the odd positions of that
result and expands each selected zero to `0` and each one to `11`.
Call the concatenated expansion E.

| Boundary | Exact tape | Bits per record |
| ---: | --- | ---: |
| 4 | X records for E | 8 |
| 5 | Y records for E | 12 |
| 6 | X records for the even positions of E | 8 |

An X record for zero or one is `10000000` or `01000000`.
A Y record is `001000000000` or `000100000000`. For each group,
[48 distinct spacetime cells](../../../Rule30/TrackRibbonPins.lean)
give two positions for X, two for Y, and one for the retained X.
All the zero padding is measured. A vacant position has every bit low.
Concatenating occupied positions is a test against the source.
It makes no changes to the orbit and sends nothing to the alarm.
The first X uses the literal itself. The banks are sampled across
ages zero to four, with overlapping times between the generations.

[Theorem `all`](../../../Rule30/TrackRibbonSource.lean) equates the
measured input and all three streams to their sources, for every
length `4m+1`, including `m=0`. The [proof for a whole
stream](../../../Rule30/TrackRibbonColumns.lean) uses the same local
transition at every group.

## What carries the phase

For each letter put its literal followed by a second copy in the
[control stream](../../../Rule30/TrackRibbonBoard.lean). Replace only
the second copies at useful indices by a constant one. The group
`a b d c` therefore occupies `a a b b d 1 c c`. The doubled inactive
letters contribute zero net parity. The useful letter appears once.
The [periodic receiver](../../penta/parity/README.md) supplies a fixed
initial mark, a constant final high and an inverse preparation of these
controls. No expansion, prefix parity or halt bit is supplied.
This preparation can change many initial sites when the word changes.
For two inputs differing in one useful letter, the entire rows at
that letter's launch differ at exactly one site.

Set `n=2|w|` for the input w. The finite patch occupies sites 1 through
`13281+8085n`, with western period 533 and a blank eastern tail. For
group i, starting from zero, the useful contact has

```text
j = 8i + 4
t = 274 + 195j
z = 13418 + 8085n − 90j
```

Let P be the parity of the expanded length before this group. The
following entries are [individual ordinary cells](../../../Rule30/TrackRibbonGate.lean).

| Tick | Site | Value |
| ---: | ---: | --- |
| t | z | literal d |
| t | z+5 | P |
| t+2 | z, z+1, z+2 | three copies of d |
| t+3 | z+2 | 1 exactly when d and P are both zero |
| t+3 | z | d |
| t+6 | z+1 | P XOR (1−d) |

A zero contributes one symbol and switches the phase. A one contributes
two symbols and leaves the phase alone. Exactly one of the two ones
survives. The age-three sites are the two high positions of the final
X bank. [Theorem `transfers`](../../../Rule30/TrackRibbonSource.lean)
identifies the incoming and outgoing phases with the lengths of the
actual variable expansions.

## Causal test at one generated site

On an input beginning with `001`, the first group enters the useful
contact in controller state zero. In a separate diagnostic run, change
only site `z+2` at tick `t+2` from one to zero. The two original X
records remain. The second Y record becomes vacant. The retained X for
that group stays high in its one position.

The [local certificate](../../../Rule30/TrackRibbonReset.lean) allows
every eastern continuation. The edited run recovers a valid controller
at age 39 with a different state. The remaining controls are unchanged.
[Every later incoming phase is reversed](../../../Rule30/TrackRibbonLink.lean).
Consequently every later zero switches between retention and omission,
even if its group is arbitrarily far away. The eventual alarm reverses too.

[Theorem `deletion`](../../../Rule30/TrackRibbonControl.lean) compares
the entire edited tape with the actual tag rules. The Y tape loses
exactly twelve bits at the second Y1. The subsequent X tape equals one
full pass of that shortened tape with the same program and cursor.
The auxiliary row `prior` in the proof restores the absolute time axis
for an existing detector lemma. The diagnostic itself makes one change
and continues ordinary evolution from that instant.

## Exactly when this reports halting

The alarm is high eventually exactly when E has even length. The
[general sufficient condition](../../../Rule30/TrackRibbonStops.lean)
covers either of the following cases.

* A power-of-two length of at least two gives repeated halving to a
  singleton followed by exhaustion.
* A length `4k+3` with every `E[4i+2]` high gives a nonempty loop.
  The next halving produces even length with all odd positions high.
  Substitution then produces a fixed sweep of ones.

A [source grammar](../../../Rule30/TrackRibbonTiles.lean) gives both
outcomes without computing E. Choose a power-of-two number of tiles,
each either `11` or `001`, for the useful subsequence. Every such tile
expands to four symbols. The source halts, and the first occurrence of
`0010` is at tick `42431+25350n`. Replace any one tile by `01` and
the source loops. All the required indices remain high. The fixed
word is then absent forever. The looping result also holds for any
positive number of tiles with one such replacement.

[Theorem `controls`](../../../Rule30/TrackRibbonResult.lean) starts
with tile `11` and the first two original input bits low. Replacing
that tile by `01` changes just one useful letter. Alternatively, removing
the one generated Y1 in the diagnostic changes the continuation of the
actual source to a permanent loop. Both operations prevent any alarm.

## Reproduction

Run from the repository root. The native tools accelerate initialization
and full detector cones. The Python implementation can run without
either binary.

```sh
make preload_fast orbit_fast
lake build Rule30.TrackRibbonResult
python -m unittest discover -s tests/python/track -p test_track_ribbon.py -v
python -m research.track.ribbon.track_ribbon 001000100 --alarm
python -m research.track.ribbon.track_ribbon 000000100 --alarm
python -m research.track.ribbon.track_ribbon 001000100000000000100 --alarm
python -m research.track.ribbon.track_ribbon 001000100000000000100 --alarm --remove
```

The first two inputs differ in their third bit. The positive run
halts after 464 source pops and gives its first alarm at tick 498731.
The negative run repeats a source configuration at pops 368 and 424.
No alarm occurs in the replay. The theorem rules out all later hits.

The last two commands use useful letters `11001` and reset the generated
copy at tick 1056, site 352630, only in the diagnostic. Both have
the same control stream. The ordinary source halts after 992 pops.

| Measurement | Ordinary | Diagnostic |
| --- | --- | --- |
| X, Y, next X lengths | 64, 96, 32 | 64, 84, 32 |
| Incoming phases | 00010 | 01101 |
| Outgoing phases | 00100 | 11011 |
| Retained zero at tick 4177, site 351190 | 1 | 0 |
| Retained zero at tick 5737, site 350470 | 0 | 1 |
| First alarm through tick 1107131 | 1107131 | absent |

The final X tapes happen to agree in this example. The two zero
positions have exchanged roles, as their physical readings show.
The [script](track_ribbon.py) advances an exact finite cone from tick
zero for each run. Source comparisons use single-bit tag steps. An absent
hit in a simulation is only a finite check. The all-time claims use
the Lean proofs.
