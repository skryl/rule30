# One-column alarm for Bobbin depth equality

[Lean](../../../Rule30/CopperLoomWitness.lean) · [Replay](copper_loom.py) · [Tests](../../../tests/python/copper/test_copper_loom.py)

Two independent depth words each place **two local toggles** in a
periodic row. For this family of the [five-rule Bobbin
program](../../forward_loom_bobbin/depth/README.md), the first pair of successive
zeros at **site 2** occurs iff the binary cyclic tag computation empties.
The detector watches from tick zero and has no operands, lengths,
trial index, end date or queue decoder. Unequal inputs keep the ordinary
eleven-tick clock forever.

The depth parameters are unbounded. No finite-state reader of the
serial X/Y inputs can make every one of these decisions. The Rule 30
installation uses space proportional to the expanded inputs. It compares
their lengths by arranging two independently positioned signals. The
physical decision appears ten ticks after initialization, before the
receiver hears it. This does **not** show that a general moving queue
caused the signal or that the gate can be reused.

## Legal inputs

Use the cyclic appendants `10000, 00100, 01000, 0, 00110` from phase
zero. For H(0) = 0 and H(3) = 333033 let U(n) = Hⁿ(3333). Take the two
words U(2i) and U(2j). The [Bobbin
comparison](../../../Rule30/ForwardLoomBobbinCompare.lean) proves that exhaustion
is equivalent to i = j for each of the following representations.

* Write 0 as P and 3 as B. Concatenate both words in that code.
* Write 0 as XXXYXX and 3 as XYXXXX, concatenate both, then add
  XXXX and a single binary zero. Here X = `01000`, Y = `00100`.

The same hardware covers both forms when given the two operands
separately. For a **single stream** of X/Y choices, insert five X's
between them. The first two generations then give exactly the same
FIFO as before insertion. The five X's increment the write position
five times without emitting a digit. This works regardless of its
incoming value.

The [single-stream parser](../../../Rule30/CopperLoomStream.lean) consumes
six-letter groups until neither slot one nor slot three is Y. That
is the spacer. It counts each operand's groups separately. It never
compares them or derives the depths. The [encoding](../../../Rule30/CopperLoomEncoding.lean)
is effective from the X/Y choices. Its theorem is restricted to
these well-formed pairs. `separatedNonregular` shows that even a reader
allowed arbitrary answers outside the family cannot recognize all
correct inputs with finitely many states in a single left-to-right pass.

## Autonomous equality gate

Let a and b be the two counts of expanded digits. For each count n
separately, use station k = 3n+2 and its origin B = 9+286k. Start on
the [Flare](../../compass_queue/flare/README.md) background with bit `bit(38+x)`
at coordinate x.

| Operand | Initial toggles relative to its own B |
| --- | --- |
| First | +10 and +13 |
| Second | +11 and +16 |

These four sites are always distinct. The west and east exteriors
are fixed, each of period 143. In particular the installer never
overwrites an earlier bit to perform an equality test.

At the earlier station, x = B+10 at tick ten holds the AND of the two
local requests. A single request closes a permanent shield by tick 16.
Even an arbitrary suffix beginning at B+43 cannot break it. If both
arrive, the ten-bit traveling profile 320 is present at B at tick 33.
It moves west by 13 cells every 26 ticks. The first station loss is at

    50 + 572k = 1194 + 1716n.

Every earlier reading agrees with the original clock. Flipping only
the physical AND bit on a diagnostic copy reverses the result in
both directions, including when a later station is also present.
The ordinary run makes no changes. See [gate](../../../Rule30/CopperLoomProbe.lean),
[branches](../../../Rule30/CopperLoomSignal.lean), [clock](../../../Rule30/CopperLoomClock.lean)
and [diagnostic](../../../Rule30/CopperLoomDecision.lean).

## A second causal check after a long delay

Let p be the smaller count. At tick 572p+11 the eight cells starting
at 592+572p are `01101001` on equality and `00111110` otherwise.
The second cell is the decision bit. Flipping only this cell on a copy
also reverses the outcome. The same contrast holds at every intermediate
[Lyre](../lyre/README.md) crossing. These moving samples are proof witnesses.
The fixed receiver never selects a date or follows a moving position.

[Cost](../../../Rule30/CopperLoomCost.lean) bounds the number of ordinary
source commands in the equal case. After the first two generations,
the queue of one positions loses one substitution level per pass.
The resulting geometric bound shows the tag tape is already empty
by source command 572p+11 on equality. It stays live forever on
inequality. [Witness](../../../Rule30/CopperLoomWitness.lean) proves that
the moving bit agrees with this test. This command-count comparison
does not identify the intervening Rule 30 rows with the full tape.

## Independent checks

Each row below used the single-stream form, including the five-X spacer.
The depths are 2i and 2j. A dash records absence through the replay
horizon. The Lean proofs establish permanent silence.

| i | j | First empty command | First 00 | After either individual edit |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 668 | 8,058 | — |
| 0 | 1 | — | — | 8,058 |
| 1 | 0 | — | — | 8,058 |
| 1 | 1 | 17,988 | 213,978 | — |

```sh
lake build Rule30.CopperLoomWitness
python3 -m unittest discover -s tests -p test_copper_loom.py
make orbit_fast
python3 -m research copper_loom 1 1 --diagnostic
```

The Python replay checks site 2 first and executes the literal source
sweeps separately. The physical replay cost grows rapidly because
U(n) has 5ⁿ⁺¹−1 digits.
