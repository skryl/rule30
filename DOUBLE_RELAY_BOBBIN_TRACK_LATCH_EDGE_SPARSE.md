# A 48-state listener for recurring losses

The [Edge compiler](DOUBLE_RELAY_BOBBIN_TRACK_LATCH_EDGE.md) emits a high-only stream. The [budgeted listener](DOUBLE_RELAY_BOBBIN_TRACK_LATCH_EDGE_BUDGET.md) can cover a fixed total number of missing highs. Here the total number may be infinite.

After an arbitrary missed prefix, let at least eight **retained highs** separate any two losses. The received stream can begin anywhere and the listener need not know a common transport delay. For either the prepared or the literal Walker clock, the following equivalence is proved in Lean.

* `Edge.Script.sparse` says that arbitrarily late permanent alarm is equivalent to halting of the original two-counter program.
* `Edge.Script.sparse_safe` proves that even one alarm implies halting under the weaker assumption of five retained highs between losses.
* `Edge.Sparse.deadline` guarantees a latched alarm after the sixth terminal target pair. If the underlying latch has reached its seed at command `i` and service starts by the first high at `Duo.mark (i+20)`, the alarm is true at every tick strictly after `Duo.mark (i+234)`. These are unpadded command indices converted to physical high dates. From the standard seeded small example they correspond to expanded command indices 60 and 514.

## Listener and proof

Each tick has a single bit telling whether a high was delivered then. The listener stores an elapsed residue modulo seven, with an extra value for no previous high, and a six-valued control. A received high matches if the elapsed residue is 5 on the prepared clock or 3 on the literal clock. After sampling each high, the timer starts the next tick at 1.

A first match arms the next four received intervals. Each further high without a match decrements the arm down to zero. Silence leaves the arm unchanged. A match while armed enters the permanent alarm state. There are 48 timer and control combinations, including some redundant states. The pulse count in the proof is a specification only.

On a nonhalting run no two **consecutive authentic** highs match. Each observed match would require an omitted high strictly between its endpoints. Two matches close enough to latch would entail two omissions separated by at most four received highs. This proves soundness.

On a terminal run a target pair begins every fourth authentic high. With eight retained between losses, losing a second endpoint preserves both of the next two pairs. Losing a first endpoint protects the next pair and at least the first endpoint of the one after that. If that second endpoint is lost, the next two pairs survive together. Thus even if the first pair survives and the second is damaged, two successive intact pairs occur among the first six. Their ending highs are at most four received intervals apart.

The spacing and deadline bounds are sharp for this transition rule on the small replay example. Number highs from zero.

* In the live example, deleting 1 and 6 leaves four retained between losses and produces two spurious hits four intervals apart.
* In the terminal example, deleting 2, 10, 18 and so on leaves seven retained between losses. The seven surviving clock phases repeat. There is only one hit in each seven-interval period, so the listener never latches.
* Deleting 6 and 15 leaves eight retained between losses. The listener first latches at the last high of the sixth pair.

The statements concern exact Walker dates with a constant delay. There is no insertion, retiming, or physical implementation of the external listener in this result.

## Reproduce

```sh
lake build Rule30.DoubleRelayBobbinTrackLatchEdgeSparseScript
python3 double_relay_bobbin_track_latch_edge_sparse.py
python3 double_relay_bobbin_track_latch_edge_sparse.py --literal
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_latch_edge_sparse.py
```

The executable replays the tuned payload `001` on the singleton seed and the live input `00000000001`, losing every ninth high from index 6. It skips silent spans by modular addition. Tests cover all 48 states, arbitrary 11-tick bit words, all permitted erasure patterns over 25 consecutive highs at several cold starts, and the three boundary examples. The generic Lean proof in `EdgeSparseState`, `EdgeSparseLoss`, `EdgeSparseCycle`, `EdgeSparseRecover` and `EdgeSparseScript` applies to unbounded time.
