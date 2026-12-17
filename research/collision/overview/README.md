# A pair of edits starts an unbounded register

Use two binary inputs. Each independently changes ten cells of a common seed. With either edit alone the whole pattern translates right by twelve sites every twelve ticks. With both edits Rule 30 writes a marker, launches a pulse traveling eight sites left every twelve ticks, and starts a [register with infinitely many carry sites](../../general/ruler/README.md). A fixed sixteen-cell alarm reports the AND of the inputs. **All three inactive cases are silent at every site and every tick.**

Define the two words in physical order, left to right.

```
A = 00001000111000
B = 00001000111000111111
```

Use the 54-site patch BAB at sites 0 through 53 with B repeated on either side. The left tail ends just before site 0. The right tail starts at site 54. Input a flips sites

```
14 15 16 17 19 22 23 31 32 33
```

and input b flips the same sites shifted 20 places right. Their supports are disjoint. Each prepared bit is a constant, a copy of one input or a complemented copy.

| a | b | Patch | What happens |
| --- | --- | --- | --- |
| 0 | 0 | BAB | translates |
| 0 | 1 | BBA | translates |
| 1 | 0 | ABB | translates |
| 1 | 1 | both edits | launches the register |

## The write and its read

At tick 12, site 27 holds the initial bit at site 15 XOR the AND of a and b. On the active branch this newly written bit completes the marker `0000100011100001` at sites 12 through 27. The marker is the state-1 trit recognized by the [packet machinery](../../general/packets/README.md).

Pick any nonnegative n and look for the marker at the **fixed** starting site 12 − 8n. Some tick reports it exactly when both edits were made. Tick 12 + 12n is guaranteed on the active branch. The choice n = 2 gives a detector starting at site −4 with tick 36 as a witness. The detector can run continuously. No clock or phase computation is required to interpret a hit.

[Collision.lean](../../../Rule30/Collision.lean) proves this in `writes`, `advancing`, `silent` and `detects`. The proof of silence reduces the translated orbit to twelve phases. It covers every start position by a finite interval containing the junction and one representative of each periodic phase.

## Repeated writes

On the active branch the half-line starting at zero returns after 786,432 ticks in coordinates moving right one site per tick. The certificate packs 128 segments of 512 twelve-tick updates and verifies them in the Lean kernel. The half-line therefore launches the same trit again at each return.

The `engine` definition gives the interface required by the ruler proofs. Theorem `branch` identifies exactly which inputs change arbitrarily distant register positions at the common twelve-tick phases. Theorem `carry` shows that at depth i the bit stored in the current block controls a different site after 786,432 × 2^i ticks. That receiver is the source site of the following depth. These are statements about repeated updates on one unedited line.

Run `python3 -m research collision --depth 100 --digits 3` for an independent scalar replay. It checks the three silent branches and follows the active marker to site −788. The first three changed sites in the moving frame are −1, −3 and −6.

The input decides whether a carry process starts. The carries follow a fixed binary clock once started. A further computation would need to use those writes to select subsequent operations and generate a fresh test. This example has no such general feedback mechanism.
