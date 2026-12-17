# A common clock and a reusable receiver

The cyclic program has appendants `("", "", "1")`, with phase 2 marked.
The inputs are `000` and `001`. Both loaded rows have the same 533-site
western medium, the same 37-site spacer, the same upper header and the
same zero right tail. Exactly one site differs. Take any distance
parameter `n ≥ 0` and put `b = 41 n`. That site is `b+38`.

| Ordinary tick | Queue head or physical event |
|---|---|
| 0 | The first zero is at phase 0 |
| 4 | The local receiver is ready |
| 6 | The next zero is at phase 1 |
| 54 | Phase 2 reads the last bit at site `b+92`, with 0 representing a live one |
| 498 | The positive local receiver first accepts |
| 505 | A positive packet arrives at `b` |
| `505+129n` | The positive detector first reads `01` at absolute sites 0 and 1 |

The first two commands cost 3 and 24 strobes respectively, each strobe
lasting two ticks. Both inputs reach the same phase at the same time.
The command starting at tick 54 would cost 192 or 3136 strobes. Its
duration is unnecessary to determine where and when to read the tap.

On either history, setting only that tap low at tick 54 produces the
positive timing above. Setting it high reaches a permanently silent
set by tick 676. Two cases are ordinary unmodified trajectories, and
the two counterfactual edits test causation. There is no input-dependent
choice of western cells, inspection tick, separation or observation horizon.

## Repeated tests

When a station is in phase 4 of the medium and its next three sites
are `110` in physical order, call its following five sites `u v w y z`.
The station accepts precisely when

```text
!u || (!v && !w && (y || z))
```

Acceptance forces the first local `01` seven ticks later. Every rejection
keeps the pair dark for thirteen ticks and restores the ready condition,
with the upper continuation unrestricted. The rule can be applied again
for arbitrarily many rounds. Only the fixed pair is observed for the
alarm. Reading the five sites explains why it fires.

The loaded local receiver makes 38 consecutive rejections on the positive
run. The first 34 bytes of the two runs coincide, including actual changes
between `0x7b` and `0xfb` in little-endian packing. Their last five bytes
through tick 498 are `7b 7b 7b db 43` and `fb 7b fb 7b fb`, respectively.
For `n = 13m` the same receiver at the absolute detector makes
`38+129m` rejections before the first acceptance. The negative run
continues rejecting forever.

## Scope and replay

The raw Queue reader uses appendant lengths as a shape parameter. The
physical header stores the single bit `1`. The same header also admits
the shape for `("1", "")`, with phase 1 marked. Under that reading the
third command generates the first marked one at tick 6326 on the positive
run. Distances `n ≥ 46` place the alarm after that write. The causal
intervention still acts at tick 54 on the generating command. The proof
does not assign causation to a later edit of the generated symbol.

The recurrent receiver is unrestricted beyond its local field. Its
connection to a Queue head here covers two tapes with a fixed candidate
index, after two zero pops. Extending that connection to arbitrary
earlier appends and an unknown first marked command remains open.

```sh
python -m research watch_head_canal_common 13 --diagnostic --backend python
python -m unittest discover -s tests -p test_watch_head_canal_common.py
```

At separation 13 the first positive contact is tick 2182. The negative
and the forced-high trials reach the verified silent set.

The Lean entry point is `Rule30.WatchHeadCanalCommonSamples`. In the
Canal namespace, `Probe.low`, `Probe.high`, `Probe.signal` and
`Probe.quiet` prove the free continuation rule. The `Common` namespace
contains `common`, `twoClocks`, `activeCost`, `qualified`, `activeExact`,
`requestTime`, `noRequest`, `repeated` and `reading`. The alternative
shape uses `copyExact`, `write` and `timing`.
