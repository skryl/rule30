# A generated record bank and a two-bit dispatch on one orbit

For any cyclic tag program `p`, input `w` and two selector bits `a,b`,
the [Atlas construction](../../../Rule30/CopperAtlasResult.lean) has a
generated queue whose entire first bank can be read on consecutive
physical ranks at once. After the queue reads and rewrites that
bank, the next two ranks feed [Dart](../dart/README.md). The same
autonomous Rule 30 orbit supports all three operations.

| Generated pair | First 0110 on the logical tape | What happens to the payload | Fixed receiver |
| --- | --- | --- | --- |
| 00 | C + 3 | Drains | Reports |
| 01 | C + 3 | Drains | Reports |
| 10 | C + 6 | Drains | Reports |
| 11 | Never | Executes `p(w)` | Silent forever |

Here C = 24 × number of rules in `p` × length of `w`.
The first report is the first `01` at sites 0 and 1. Site 0 breaks
its period-13 rhythm one tick later. Neither test needs the command
number, a moving probe or a cutoff.

**Scope.** The sender is fitted to one scheduled dispatch. Both
selector bits come from the input. A later halt inside `p(w)` on
the 11 branch is invisible to these receivers. The exactness theorem
is for the generated 0110 event. Detecting an unknown halt inside the
payload remains open.

## What is stored

The [compiler](../../../Rule30/CopperAtlasCode.lean) uses a cyclic table of
M = 24 × number of rules in `p` entries. Each tape bit d gets three
successive M-cell representations with exactly one high bit each.
The offset is zero-based.

| Form | High bit at | Purpose |
| --- | ---: | --- |
| Literal | d | Original request |
| A | 15 + d | First generated copy |
| B | 5 + d | Rewritten copy |

The encoder takes the finite word `a b w`. The wrapped queue starts
with the literal records followed by `00 !a a 0 !b b`. The table
depends only on `p`. In the diagram, concatenated blocks occupy a
single tape, with the head on the left.

```text
command    phase   queue
0              0   literal(w)   00 !a a 0 !b b
K = C+7        7   A(w)         011 a b 110
K+C            7   011 a b 110  B(w)
J = K+C+3     10   a b 110      B(w)
J+5           15   B(w)         0^q
J+5+C         15   0^q          encoded(w)
J+5+C+q     15+q   encoded(w)
```

Each selector high contributes one zero, so q = a + b. Each
symbol of `encoded(w)` occupies 24 commands, with the data bit first
and 23 trailing zeros. A symbol read starting at phase 15 or 16
consumes itself without appending anything. Phase 17 activates the
first supplied rule. Subsequent simulated commands use phases
17 + 24i modulo M. [Source](../../../Rule30/CopperAtlasSource.lean) proves
the invariant by induction, including empty tapes and payloads
that halt later.

The [scanner](../../../Rule30/CopperAtlasScan.lean) and
[pass proofs](../../../Rule30/CopperAtlasMarker.lean) check every intermediate
queue, including words straddling old data and fresh emissions.
The literal tag has no marker. A false first selector emits the
left `0110`. A true first selector emits `0111`, so the right
selector can supply the first marker three commands later. With
two highs, even an inner program that emits the string `0110`
cannot create that marker in the encoded queue.

## From the bank to the gate

At command K the complete tape has already been generated. The
[rank array](../../../Rule30/CopperAtlasArray.lean) installs every bit of
`A(w) 011` at its corresponding physical rank. Reading them
simultaneously gives

```text
rank       K+1       ...       J        J+1     J+2
at K       |----- A(w) 011 -----|
at J                                      a       !b
```

Ranks are ordered by successive doublings of a moving discrepancy
period. They need not be adjacent in space. Placing one bit on the
current rank leaves all previous ranks intact. The next rank is
found by a bounded search on a cleared western continuation. There
is no fixed limit on the number of records.

The [installation](../../../Rule30/CopperAtlasInstall.lean) evolves the
planned bank to the later pair, fits the gate, and computes a
right-bounded past. Injectivity on the eastern half-lines proves
the original bank still occurs at K. The [reading proof](../../../Rule30/CopperAtlasRead.lean)
identifies both dates on the very same installed run. The
[encoding](../../../Rule30/CopperAtlasEncode.lean) has common periodic
exteriors for every program and tape.

At J the head tap carries a, and the next tap carries the
complement of b. The first travels west through a shrinking blank
corridor while the second follows its eastbound rank. On a reporting
pair the [relay](../../../Rule30/CopperAtlasRelay.lean) emits a packet before
the next queue command. The first stationary report comes after
the wrapped queue empties.

The launch uses the two command ages at K and J and a stride
101 times the header period. The positions and dates can differ
between requests. The header, recovered bank and later pair are
certified on each calibrated orbit. This construction gives no
uniform raw access protocol for later unplanned writes.

## Checking the claims

Import `Rule30.CopperAtlasResult` and use namespace
`Rule30.Copper.Atlas`.

| Theorems | Guarantee |
| --- | --- |
| `onset`, `never`, `firstMark` | First logical generation and its parse at genuine queue commands |
| `advance`, `physical` | Every live command has one physical duration on the moving queue clock |
| `firstBank`, `joint`, `trail` | Simultaneous literal ranks, then two actual operand paths |
| `execute`, `payload`, `stops` | Arbitrary inner execution on 11 and the exact condition for queue exhaustion |
| `simulation`, `begins`, `exactSignal` | Fixed-site observation equivalent to the marker for every input |
| `intervening` | Ordering through the first report on each active branch |
| `erasedHead`, `movedRead`, `erasedSecond`, `diagnostic` | Separate interventions at the two contacts invalidate the old parse and retarget the gate |

The interventions change a cell at the launch or collision and are
diagnostic tests only. All other theorems concern unedited evolution.

```sh
lake build Rule30.CopperAtlasResult
python3 -m unittest discover -s tests -p test_copper_atlas.py
g++ -O3 -std=c++17 -march=native native/copper_guard_bank.cpp -o /tmp/atlas-bank
python3 -m research copper_atlas --native /tmp/atlas-bank
```

The [independent replay](copper_atlas.py) checks 3,360 short source
runs. It also checks all 64 six-bit banks and all four pairs on
128-cell strips with a one-high header and dates 2 and 5. Selected
cases continue to the receiver. Those 256 physical tests use reduced
geometry. The full compiled dates, every later command and infinite
silence are covered by the Lean proofs.
