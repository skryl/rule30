# An unbounded lookup at a fixed station

Load three binary strings of equal length, a data string and two request strings. A request succeeds when the two request bits are both 1. **Rule 30 brings the data bit at the first successful index to a fixed station.** All inputs are on the initial row. The station watches for one sixteen-cell pattern at every tick.

* If no request succeeds, the pattern never appears.
* If the first success is at index k, counted from zero, the pattern first appears at tick **12 + 1248k**. Sites 12 through 27 read `0000100011100001`. At that instant site −110 holds data bit k, site −102 holds its complement, and the entire unread memory is present in its original encoding.
* After another 82 ticks sites −21, −20 and −19 read 1, the chosen bit and 0. Rule 30 uses this triple to put the complement at site −20 one tick later.

The signal changes what the moving data cells do. The ray traveling right from −102 reaches −20 after 82 ticks. Its complement copy has turned into the selected bit there. In place of the incoming marker, any ordinary inactive tile makes the same tap zero for both data values. Neither this update nor the following inversion requires an intervention.

## Replay

```sh
python3 -m research collision_memory 100110 101011 010111
python3 -m research collision_memory 100100 101011 010111
python3 -m research collision_memory 100110 101000 010111
python3 -m research collision_memory --check 3
```

The first two runs select index four at tick 5004. They put 1 and 0 respectively at −20 at tick 5086. The third run stays silent. The replay sets a time bound using only the string length. Lean proves the negative case for every tick.

## Why the station stays in place

Use the 156-site [switch tile](../chain/README.md). A blank tile has both inputs zero. Negative sites hold the memory. Each word occupies eight tiles with the data in the second input of the rightmost tile. Word zero ends at −1 and higher indices lie to its left. On the positive side, starting at zero, each request occupies five tiles with its two inputs in the leftmost one. A final blank caps the request tape. Every other tile is blank and both exteriors repeat B.

The successful request starts a marker at site 780k + 12 at tick 12. An inactive tile passes it to the left by 60 physical sites every 96 ticks while the unread tape moves to the right. The marker crosses 5k request tiles and 8k memory tiles. The 13k transfers move it left by 780k, exactly to the station. The first-arrival proof checks the intermediate ticks as well as all tile boundaries. The two request strings can change the selected address without changing the memory or moving the station.

## Proof map

Theorems in `Rule30.Collision.Address` use a list of request pairs and an independent list of data bits. The main theorems only require the addressed data bit to exist.

| Theorem | Guarantee |
| --- | --- |
| [`clean`, `read_tape`](../../../Rule30/CollisionAddress.lean) | Absence of earlier markers and preservation of the unread tape after any number of transfers up to its length. |
| [`base`, `switch`, `address`](../../../Rule30/CollisionMemory.lean) | The two periodic tails and the exact initial locations of individual request and memory tiles. |
| `idle`, `selected` | Permanent silence or first arrival at the fixed station with all remaining memory words in place. |
| `sense`, `without`, `lookup` | The selected bit and its following updates, plus the zero result of the same tap without a marker. |

This construction selects a read from a finite memory of arbitrary length. Reusing a rewritten word as the input to a later addressed read remains open.
