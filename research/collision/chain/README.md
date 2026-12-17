# Rule 30 reports the first shared index

Give Rule 30 two bit strings of the same finite length. It checks each pair of bits for a joint 1. Watch sites **−4 through 11** at every tick for `0000100011100001`.

* If there is no joint 1, the window never reports.
* If k is the first index with a joint 1, counting from zero, the **first** report is at tick **36 + 240k**.

Only the initial row depends on the strings. A fixed sixteen-cell detector runs continuously and can report before the rest of the string has come into causal contact with it. No phase choice or stop signal is required.

## An example

```sh
python3 -m research collision_chain 101011 010111
python3 -m research collision_chain 101000 010111
python3 -m research collision_chain --check 5
```

The first run reports at tick 996 because index four is the first joint 1. The second run stays silent. The Python replay updates all sites needed for the detector until even the last pair could have reached it. The [Lean proof](../../../Rule30/CollisionChain.lean) establishes silence for all later ticks on negative inputs.

## The orbit

Use the [two-input switch](../overview/README.md). Its 54-cell patch is followed by AAABBB to make a 156-cell tile. Tile i starts at site 156i. Both tails repeat B, aligned so a B ends just before the first tile and begins just after the last. Inputs are individually loaded into disjoint sets of ten cells. Nothing else changes with the data. The Lean list is in reverse physical order so the next tile adjacent to an incoming marker is at its head.

At tick twelve, every active tile puts a marker into the adjoining tape. The marker from the first active pair has only inactive tiles to its left. Each of these transfers the marker from its right edge to its left edge in 96 ticks. The proof tracks the complete unread tape during the transfer. Whatever happens farther right cannot affect this calculation.

After 12 + 96k ticks that marker arrives at physical site 12 + 96k, next to the untouched B background. It now moves eight sites left every twelve ticks. Another 2 + 12k advances put it at the fixed detector. The proof excludes earlier reports, including partial crossings between those twelve-tick observations. Negative inputs consist entirely of inactive tiles and the whole row translates by twelve sites every twelve ticks.

| Lean theorem in `Rule30.Collision.Chain` | Guarantee |
| --- | --- |
| `prepared`, `left`, `right`, `split` | The encoding has the two fixed periodic tails and the stated tile at every index. |
| `activate`, `pass`, `emitted` | A jointly true pair starts a marker that traverses all earlier inactive pairs. |
| `silent`, `detects`, `first_tick` | Exact stationary detection and the first tick of a positive report. |
| `engine`, `grows` | A positive input starts an unbounded register. Arbitrarily distant moving sites change on the twelve-tick phases exactly for the positive inputs. |

The active register can perform the repeated carries in [RULER.md](../../general/ruler/README.md). The first hit already settles the set-intersection test. Computing independently chosen future switch inputs from later carries remains open.
