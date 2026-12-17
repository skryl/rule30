# Literal X/Y records for Bobbin

[Shuttle](../shuttle/README.md) can start with a fixed empty
receiver, load one literal per visit and then perform exact
[Bobbin FIFO](../../forward_loom_bobbin/fifo/README.md) pops. Two versions answer
different questions.

* [Uniform](../../../Rule30/TagRelayApexShuttleUniform.lean) gives a single
  finite-patch encoding of the raw input for all admitted lengths.
  The fixed 64-cell detector fires eventually iff the ordinary Bobbin tape
  empties. The clock and patch size depend only on input length.
* [Input](../../../Rule30/TagRelayApexShuttleInput.lean) continues the FIFO forever.
  Its fixed detector fires exactly at empty returns. Its periodic western
  exterior can depend on the word.

## Source and literal interface

Write X = 01000 and Y = 00100. The input is
`X^l Y X^m Y X^r 0`, including that final **one zero**. Let
`u = 0^l 1 0^m 1 0^r` have length w. The assumptions are

* l+m+r = 4 modulo five,
* a = (2+l) mod 5 belongs to {1,2,4},
* b = (2+l+m) mod 5 belongs to {1,2}.

The three gaps can grow independently in steps of five. The family
contains both exhausting and infinite computations. The
[counting identity](../../../Rule30/TagRelayApexShuttleCount.lean) gives FIFO
state `(write 0, [a,b])` after two source generations. The loader
computes this state in Rule 30. The encoder only extracts the third bit
of each group of five. Table j depends on j, w and the single literal
`u[w-1-j]`. Station phase 10 is fixed. The launch tape is obtained by
the usual western inverse. One differing literal changes one table,
which can affect many physical sites in the inverse.

At 541959 ticks per visit, the first Y from the right sets the second
pending residue b. [Retention](../../../Rule30/TagRelayApexShuttleRetention.lean)
reads b = 2 directly at site 5 at ticks
`541959*(r+1+j)` for every 0 ≤ j ≤ m. The next Y encounter writes the
front residue and keeps b. The elapsed visit count fixes the residue
choices because a = 2−(r+1+m) and b = 1−r modulo five. The first pair is
rotated within its four-state cycle to cancel the effect of the remaining
X visits.

## Perpetual FIFO and one-cell check

The command word repeats w literal visits and eighteen standard FIFO
visits. By the next repetition the surviving live states contain only
a binary pair. On these states each literal visit rotates that pair by
one pop. Empty stays empty. [Reuse](../../../Rule30/TagRelayApexShuttleReuse.lean)
proves exact FIFO state at every return beginning with visit w, even
through unboundedly many repetitions. `Load.realization` includes all
ticks, so no alarm can occur in the initial scan or between returns.

For l = 2+5i, m = 2+5j, r = 5k, [Load.family](../../../Rule30/TagRelayApexShuttleReturn.lean)
compares two Rule 30 futures on the same installation. At tick
`541959*(r+1+m)+440031` a generated high is present at site 42512.
Clearing just this cell changes the pending pair from [4,1] to [1,1]
after a further `101928+541959*l` ticks. The older 1 survives. Unedited,
the detector fires ten visits later and every visit thereafter. Edited,
it never fires. No external edits are used in the simulation itself.

## One fixed exterior for every length

The finite version uses the same w literal visits and the first ten
FIFO pops. All six pairs have reached either empty or the invariant
binary cycle by then. One more [command](../../../Rule30/TagRelayApexShuttleTerminal.lean)
writes the guarded pair 01 for empty or 11 for live. At
`T = 541959*(w+11)` the work station has completed this projection.
Let `m' = 20+floor(T/4)`. The station is at site `65+120*m'`.
The patch has between 25T+2151 and 25T+2251 cells, all east of
the detector. The west has fixed period 101 and the east is blank.

`Uniform.physical` and `Uniform.first` use the 64-site remote receiver
on −60 through +3. Its first match occurs at exactly
`T+78+820*m'` iff the raw source eventually empties. Otherwise no tick
matches. The result makes no assertion about later matches after one
has occurred. The clock measures the bounded FIFO decision after the
two-generation reduction, independently of when the raw zero tail
clears. This family still has just two Y markers and at most three
pending ones during the later pops. It leaves arbitrary FIFO storage
and general Bobbin exhaustion open.

## Checks

```
lake build Rule30.TagRelayApexShuttleUniform
python3 -m unittest discover -s tests -p 'test_tag_relay_apex_shuttle*.py'
python3 -m research tag_relay_apex_shuttle_load 001001
python3 -m research tag_relay_apex_shuttle_load 001001 --flip 3
```

Tests compare compiled switch actions with literal source generations
and subsequent pops over three command periods. Both six-visit
3,251,754-tick AVX512 replays above were run directly from one cone
each, including a seven-bit arbitrary western continuation.

| Edit | Station phases | Delivered crossing bits | Pending residues |
| --- | --- | --- | --- |
| none | 10,9,9,9,15,15,15 | 011100 | 4,1 |
| visit 3 | 10,9,9,9,14,0,8 | 011000 | 1,1 |

[tag_relay_apex_shuttle_uniform.layout](tag_relay_apex_shuttle_uniform.py)
accepts the raw X/Y tape and returns tables and geometry. Full patch
materialization is explicit via `.board()`. For the example the uniform
patch takes 230,334,750 sites and the projected first date is
1,897,956,281 ticks. The common-tail claim uses the Lean proof and
compiled command tests. The large uniform cone was not replayed.
