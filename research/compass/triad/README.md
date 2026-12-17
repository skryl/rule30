# All three-entry marked cyclic tag systems are decidable

Given **any three binary appendants**, a designated phase and an arbitrary binary input, a finite algorithm decides whether a one is ever read at the designated phase. Empty tape is silent. No bound is assumed on the appendants or the input.

This rules out universal halting by this marked source convention on the three-entry [Ring](../ring/README.md), even if the program as well as the input is effectively chosen. Composing such a compiler with this algorithm would decide the original halting problem. This conclusion concerns the designated-one event. The empty-tape stopping convention, larger cyclic tables, other Ring computations and Rule 30 in general are separate questions.

## The theorem

In `Rule30.Rotor.Front.Pair.Compass.Triad`, [allTables](../../../Rule30/CompassTriadSource.lean) has the following type, with `t : Plan.Target`, `h : t.prog.size = 3` and `w : List Bool`.

```lean
decideThree t h w = true ↔ Halts CTS.next t.marked (CTS.initial t.prog w)
```

[bounded](../../../Rule30/CompassTriadSource.lean) gives a uniform generation cutoff. A generation reads exactly the tape present at its beginning. If the input contains n ones, any first marked generation has zero-based index at most

```
3 × 3^(4n+1) + 32.
```

This coarse upper bound allows a simple total Boolean procedure in Lean. Several cases have much smaller bounds, as shown below.

## Read the ones alone

Use colors 0, 1, 2 for phases, rotated to put the mark at color 2. Replace a tape by the list of colors of its ones, in order. Keep one additional phase p, the phase immediately *after* the tape. A mark in this pass is exactly the presence of color 2.

For a color a let d(a) be its appendant length modulo three. Let R(a) be the list of positions of the ones in that appendant, starting at zero and reduced modulo three. To build the next generation, process every color a of the current list in order.

1. Emit the block `p + R(a)`, adding modulo three to each entry.
2. Advance p by d(a).

The new state consists of the final p and the concatenated blocks. This handles arbitrary zeros and trailing gaps. [Index](../../../Rule30/CompassTriadIndex.lean) and [Source](../../../Rule30/CompassTriadSource.lean) prove that the construction commutes with every full pass and preserves reports exactly.

During a silent computation only 0 and 1 occur. An empty R deletes its parent. A nonempty R is monochrome if all its entries are equal. Otherwise call it mixed. **A mixed R permits at most one incoming p that avoids emitting 2.** Any two distinct residues forbid two distinct phases. An R containing all three residues permits none.

## Exhaustive cases

[cutoff](../../../Rule30/CompassTriadBound.lean) puts the following arguments together. Each number refers to the first marked generation, if there is one.

### One deleting color

Let a delete and call the other color b.

* **Mixed R(b).** Every silent output is a power of one word W. If these outputs stay nonempty and silent for long enough, b occurs in W. The incoming phase of W is forced by the first b it contains. Two successive nonempty powers must therefore begin at the same phase. A single copy resets that phase, either because only one copy was present or because the second copy requires it. All future powers stay silent. The bound is 3. See [Repeat](../../../Rule30/CompassTriadRepeat.lean).
* **Monochrome R(b) and d(b) = 0.** Each b-run is replaced by a monochrome run or vanishes. Every erased a-run strictly reduces the total number of runs. If the current word contains only b, the next word is all b, all a, empty or immediately marked. The bound is n+1. See [Runs](../../../Rule30/CompassTriadRuns.lean).
* **Monochrome R(b) and d(b) nonzero.** Three consecutive b's force a mark in their output, since their incoming phases cover all three values. A production of length at least three therefore has bound 2. With production length two, a bb pair can yield at most one further bb pair. After the first generation the b count is at most 2n and cannot increase before a hit. All silent lengths are at most 4n. Shorter productions cannot increase length. See [Pairs](../../../Rule30/CompassTriadPairs.lean).

The last argument uses finite counting. Encode a color list recursively by `C([]) = 0` and `C(i :: w) = 1 + i + 3 C(w)`. A state has code `p + 3 C(w)`. It is injective and is less than `3 × 3^(m+1)` for lists of length at most m. Before a first hit no state can repeat. [Finite](../../../Rule30/CompassTriadFinite.lean) proves this bound.

### Both colors productive

* **Both increments zero.** The outputs form a fixed substitution on two silent colors. Any reachable mark is at distance at most two in the color graph. See [Basic](../../../Rule30/CompassTriadBasic.lean).
* **Only d(a) nonzero.** The third a forces a mark in its children. Between a's the other color never changes the phase. Two successive generations without a, before a later first hit, are impossible. The bound is 6. See [Single](../../../Rule30/CompassTriadSingle.lean).

For the remaining cases both increments are nonzero.

* **A mixed production.** Choose the mixed color a. For any three successive tokens whose outputs are silent, the phase p alone determines the first token. When a is illegal, it must be b. When a is legal, starting instead with b would force the next two colors to be b, since the phase cannot return to p until the third b. Three b's cannot be legal. This gives a forced color f(p). See [Forced](../../../Rule30/CompassTriadForced.lean).
* **Two monochrome productions.** If one production has size three or more, any use of it forces three identical children. They force a mark if these children are not already marked. Avoiding this parent for three tokens also forces a mark. Otherwise both sizes are one or two. When both are one, length stays constant, so finite counting applies. If either size is two, the five-token obstruction below gives bound 6.

### Why nine phase pairs settle the mixed case

Keep a pair (p,q) of incoming phases, one for parents and one for their children. At each parent compute a = f(p) and check that the emitted block follows f starting at q. Update p by d(a) and q by the sum of increments along the emitted block.

There are nine pairs. If all first nine checks succeed, every later check succeeds. If a first mark were at generation 13 or later, concatenating the first nine generations would provide at least nine parents following f, and their children would follow f too. The additional silent generations justify the three-token lookahead even at the end of each concatenation. The checks would therefore succeed forever. [Closure](../../../Rule30/CompassTriadClosure.lean) shows that this preserves the forced-color condition generation by generation and rules out the supposed mark. The bound is 12.

### The five-token obstruction

For monochrome rules of sizes one or two with some size two, check paths from all possible pairs (p,q). At each step try both parent colors. Require that the child block and all its children avoid 2. Update both phases as above, using the chosen color.

[Five](../../../Rule30/CompassTriadFive.lean) checks all 972 starting cases in Lean's kernel. There are four choices of the nonzero increments, nine choices of the two residues, three growing size pairs and nine phase pairs. No path has five steps. [Trace](../../../Rule30/CompassTriadTrace.lean) proves that any first mark at generation 7 or later would supply such a path using the first five generations and their two successive outputs.

The independent replay finds the following maximum path lengths.

| Maximum length | 0 | 1 | 2 | 3 | 4 | 5 or more |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Cases | 498 | 288 | 150 | 24 | 12 | 0 |

## Checking the result

```sh
lake build Rule30.CompassTriadSource
python3 -m unittest discover -s tests -p test_compass_triad.py
python3 -m research compass_triad --five '' 1 10 001 000
python3 -m research compass_triad --rules '0101100100,0010,' 110 110110 100
```

The second program illustrates a silent growing computation. On `110` the first ten generation sizes in ones are 2, 5, 11, 20, 41, 83, 164, 329, 659, 1316. The forced-stream test rejects eventual marking. The same program marks `110110` in generation 1 and `100` in generation 2.

The [replay](compass_triad.py) uses the smaller bounds from the proof where available. It shares repeated subwords of growing outputs and detects exact cycles in bounded-length cases. The [tests](../../../tests/python/compass/test_compass_triad.py) compare with ordinary binary passes, recompute the finite obstruction and check concrete cases. These are source calculations. No physical detector is supplied or assumed.
