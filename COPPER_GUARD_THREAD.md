# A protective bit after arbitrarily many live Siren writes

One program and a single compact station serve all the pairs of each
size. Within a pair the two equal-length source inputs differ at exactly
one bit. Both keep rewriting ordinary records. One eventually produces
a generated `0110` and the other keeps its live queue forever.

## Source

Use the four appendants `ε, A, B, ε`, with `A=1000` and `B=0001`.
Mark a high read at phase zero. For size s and slot j from 0 through s,
take the following word, where powers mean repetition.

```text
I = 0100
I^j 01x1 I^(s−j) 0^(4(s−j)+1)
```

The literal x is 1 on the positive branch and 0 on the quiet branch.
The Lean parameter b is its complement, the desired raw bit at contact.

* At source step `4j+2`, both runs have already issued j+1 writes of A.
  Their compiled launches agree in time through the differing command.
  Every earlier head has an identical physical trace on its moving ray
  at every later tick. The differing command has complementary traces.
* The high x inserts B behind j+1 generated A records. Both runs read and
  rewrite those records before step `8s+9`. At that point the positive
  tape is `B A^(s+1)` and the quiet tape is `A^(s+1)`.
* The final high of B triggers the first marked read at step `8s+12`.
  The positive Siren compilation then consumes and rewrites another s+1
  ordinary records before the flag reaches the head. The quiet run
  continues its ordinary rotation forever.

## Physical comparison

At compiled command `K=48s+68` the leading head is 0 on the positive
run and 1 on the quiet run. Each is present literally on the same rank
at its own launch. The positive pop is still active at the common
contact T. Its launch was strictly earlier. The quiet launch is earlier
still. A shared phase choice makes the raw contact low on each positive
and high on each quiet run.

The 68-cell table has a base period of `2^40`. Relative to a virtual
baseline input `I^(s+1) 0`, slot j has age differences of 2-adic orders
`16j+9` and `16j+13`. These are all distinct. As in
[Batch](COPPER_GUARD_BATCH.md), the multiplier is calibrated backwards
over the possible slots, using only the initial words and clock phases.
The actual slot and x are supplied after the layout is fixed.

The [compact station](COPPER_GUARD_COMPACT.md) watches the same 01 at
sites 0 and 1 on every tick. Its western half-line through zero has
exactly the same history across all runs up to and including the first
positive report. A single **diagnostic** flip at contact cancels the
positive report forever or creates it on the quiet run. A separate flip
at the true launch changes the tap at contact. Neither edit is applied
in the original runs.

The moving interpretation and unique duration are proved at every
compiled command. The physical initial rows can differ west of the
distinguishing ray. Only the source words and their Siren encodings
are claimed to differ by one bit. The calibration serves a restricted
input family and schedules a single opportunity from the size. It
does not recognize arbitrary halting times.

## Checks

The Lean namespace is `Rule30.Copper.GuardThread`. See `writes` and
`later` for the actual paired writes, `border`, `common` and `diverge`
for the exact ray boundary, `exactAlarm`, `broken` and `uniform` for the
station, and `survivor` and `retained` for the delivered bit. The
`Rail` namespace contains the reusable timing and receiver lemmas.

```sh
lake build Rule30.CopperGuardThreadResult
python3 -m unittest discover -s tests -p 'test_copper_guard_thread.py'
```

The Python checks cover finite source traces, timing and synthetic
anti-periodic calibrations. The physical and infinite claims rely on
the Lean proofs.
