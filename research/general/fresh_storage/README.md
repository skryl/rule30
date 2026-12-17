# A growing word feeds reusable registers

On one fixed Rule 30 row, a single digit grows into a word whose **minimum length tends to infinity**. Each pass uses a four-symbol transducer. At unboundedly many expansions the old final digit is updated, the resulting carry passes into previously untouched storage, and a newly changed bit affects recurring physical writes. Undoing just that one change in a diagnostic copy changes a target update in every two subsequent bursts, after the receiver starts.

The first such connection is small. On the original row, tick 9 supplies a bit to a reader operating from tick 168 at 256-tick intervals. Restoring just that bit to background at tick 9 reverses every subsequent choice between two targets.

## Replay

The moving coordinates below name physical site `j+t` at tick `t`. On the initial row put bit `j mod 19` of 500431 at every negative site `j`, with bit zero the least significant bit. Put zeros at and to the right of zero. This is the same `Rotor.start` used by the [retained bank](../retained/README.md).

```
python3 -m research fresh --check
python3 -m research fresh --suppress
```

For the second command, the word table still shows the unedited row. The switch controls only the diagnostic reader. The check compares 128 passes against raw Rule 30 and tests ten visits in each copy.

| Pass | Minimum word |
| --- | --- |
| 0 | 2 |
| 1 | 231333113 |
| 2 | 2030103202311 |
| 3 | 23003302310321 |

At physical tick 8 the cells at moving positions −17 and −16 read `10` on both the original row and the uncut periodic background. Their neighbors at −15 and −14 read `01` on the original row and `11` in the background. Applying Rule 30 to these four cells gives `11` and `01` respectively at −17 and −16 one tick later. Thus −17, the physical site −8 at tick 9, changes for the first time relative to background. It is the low data register X.

The four wires A, X, Y, T occupy moving coordinates −16 through −19, in that order. Each entry tick is identified by a 15-bit control word 0x7b97 on −15 through −1, least significant bit first. The samples below come directly from Rule 30.

| Entry | AXYT | +104 | +113 | +139 | +214 | +244 | +256 | Target changed from +113 to +139 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 168 | 0001 | 1101 | 0101 | 1000 | 1010 | 1000 | 1000 | T |
| 424 | 1000 | 0010 | 1011 | 0101 | 0110 | 0010 | 0011 | Y |
| 680 | 0011 | 1111 | 0111 | 1010 | 1001 | 1011 | 1011 | T |
| 936 | 1011 | 0000 | 1000 | 0110 | 0101 | 0000 | 0001 | Y |

At +104, A has complemented. The selected X or Y has also complemented and its old value has been XORed into T. At +113 the resulting X addresses a second write. By +139 this has toggled exactly Y or T. From +214 to +244, the current A selects X or Y for another toggle. All three bits AXY are handed to the next entry unchanged across the last 12 ticks, even after any diagnostic replacement of the triple. The full entry-to-entry map is

```
(A, X, Y)  →  (¬A, X, Y xor A xor X)
```

X is zero at each ordinary entry. Suppressing only its first change at tick 9 makes X one at every entry. The targets then alternate Y, T, Y, T. This comparison concerns the **changes** in Y and T, so earlier differences in their contents cannot by themselves account for the result. [FreshDemo](../../../Rule30/FreshDemo.lean) proves the expansion, first arrival, gate equations, retention and target reversal for every visit.

## Exact growth

A digit at index `i` on pass `n` is the pair at moving coordinates `−2i−1, −2i` at tick `n+i`. Read it as `2a+b`. The reference digits are the corresponding pairs of the uncut periodic row. The finite word stops just after the last digit differing from reference. Reference digits may occur inside this word. This length counts the shortest prefix required to reproduce the exact current diagonal by appending its periodic tail.

The input carry is zero. For each digit `x`, the output is `−x`, `x+1`, or `−x−1` modulo four according as the carry is zero, one or at least two. The output becomes the next carry. Once the old word is exhausted, the transducer continues with reference input until the carry agrees with the next reference. It then discards any trailing matches. The phase of the reference repeats every 3,705 passes. A synchronizing digit occurs within every 3,705 positions, which bounds the growth in one pass by 3,706. Shrinkage is at most one.

Every finite patch between the same two backgrounds admits this finite description. Each fixed moving coordinate behind a blank front has a power-of-two period. On the uncut background it visits both values at suitable multiples of that period because the background rotates by 15 sites every 195 ticks. The finite speed of propagation keeps sufficiently distant cells on background until arbitrarily late. As a result, a repeated complete diagonal would contradict a later first change.

For length at most K, the first K digits and reference phase repeat with period dividing `3705 × 4^K`. The same residue cannot occur twice at lengths at most K, because those data determine the entire diagonal. Each K therefore admits at most `3705 × 4^K` visits of length at most K. This proves eventual growth past every bound without requiring monotonicity.

## From the end of the old word to future writes

At the first pass reaching a chosen digit, the previous word may have shrunk below its earlier maximum. The digit at the old end differs from reference. Its new value becomes the outgoing carry. Every intervening digit through the chosen one passes on a discrepancy. Matching the reference at any of them would force the rest of the previously untouched tail to match too. In a diagnostic copy, restoring only the two cells of that carry to background leaves all the subsequent incoming digits unchanged and prevents the rest of that pass from changing the untouched suffix.

For unboundedly many such expansions on the unmodified orbit, one of the two newly reached cells is in a retained receiver. The first changed bit cannot lose its causal effect at its own moving coordinate, since changing it leaves all coordinates strictly to its right untouched. A high-address read detects any of the three single-bit changes in the register through at least one target toggle. There is one high-address read in every consecutive pair of entries. The argument establishes sensitivity to a first write through many later updates. It does not say the bit stays constant between samples.

| Lean source | Main result |
| --- | --- |
| [Fresh](../../../Rule30/Fresh.lean) | First activation at every moving coordinate and its two incoming neighbors |
| [FreshScan](../../../Rule30/FreshScan.lean) | Reference synchronization and finite initial transient |
| [FreshWord](../../../Rule30/FreshWord.lean) | Exact finite pass, minimum length, physical row decoder and one-step bounds |
| [FreshGrowth](../../../Rule30/FreshGrowth.lean) | No repeated diagonal, bounded visits to short words and divergence of minimum length |
| [FreshReceiver](../../../Rule30/FreshReceiver.lean) | Single-bit first-write diagnostics at the two overlapping banks |
| [FreshCarry](../../../Rule30/FreshCarry.lean) | Carry transmission and physical suppression of growth across an untouched suffix |
| [FreshArrival](../../../Rule30/FreshArrival.lean) | First arrival at every positive digit and the path from the old end |
| [FreshNetwork](../../../Rule30/FreshNetwork.lean) | `network` and `Path.used` combine unbounded arrivals with recurring receiver updates |
| [FreshDemo](../../../Rule30/FreshDemo.lean) | The 256-tick example on that very row |

The end digits obey the fixed transducer. The proof gives no programmable rule for choosing successive carries from earlier retained gate results. A cyclic tag simulation and a halting detector remain open.
