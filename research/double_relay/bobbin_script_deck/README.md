# A rewindable script and three counters on Track

The interpreter in [DOUBLE_RELAY_BOBBIN_SCRIPT.md](../bobbin_script/README.md)
can read different finite programs from the input using a single table.
`Rule30.DoubleRelay.Bobbin.Script.Deck.correct` proves that all its live
controller rounds are legal and that the controller empties exactly
when the script machine halts. The table does not depend on the
script length, register values or number of rewinds.

## How a read works

For a bit list `u`, let `D(u)` take the XOR of each bit with the previous
one, starting with an implicit low. The empty script encodes to the
empty list. The recursive rule is

```text
encode(b :: rest) = D(encode(rest) ++ [b])
```

This takes exactly one slot per script bit. Each slot stores both
its initial and current bit. To read, the script slots toggle a
running parity and store its value from **before** the toggle.
The resulting word is `0 :: encode(rest)`. The final parity is
exactly `b`. Earlier padding zeros remain low, so after every read
the consumed prefix has become zeros. Reading past the end emits
low forever. A rewind copies the immutable bits back into the current
bits. These identities are `Track.Script.consume`, `consumeFrom`,
`Script.Deck.Tape.pop` and `Tape.rewind`.

The [two-bank counter representation](../../double_relay_bobbin_track/twin/README.md)
extends to X, Y and Z. Each bank also contains a copy of the script.
On a read, the left copy starts at low and the right copy starts at
the left copy's final parity. The separator records that parity.
The two identical script copies ensure that the parity of the entire
prefix scan returns to low. A broadcast chooses the branch and XORs
the same bit into every right-hand script slot, correcting the right
copy. Both banks now have exactly the same residual word, ready for
another read. Counter operations preserve the slots, and script
operations preserve all register counts. Each register value `v`
uses `2^v` active tokens per bank in this direct encoding.

The alphabet has 27 letters per label. The 12 ordinary items are
inert, X, Y, Z, then eight combinations of side, original and current
bits. There is a separator, a held version of each item and two
possible reports. The 18-label interpreter therefore needs 486
letters. The Python layout gives `B = 4096` and a substitution word
of 12,885,098,496 bits. The same eight ordinary appendants apply to
every run below.

## Two programs distinguished by one slot per bank

Start at label 3 with arbitrary X and Y. Labels use zero-based indices.

| Label | Stop program | Grow program |
|---|---|---|
| 0 | halt | incX 0 |
| 1 | halt | incX 2 |
| 2 | decX 1 1 | incX 0 |
| 3 | decY 3 0 | decY 3 0 |

Both machines decrement Y until it is zero. One more zero test jumps
to label 0. The first machine halts there and the second increments X
forever. The common part can last arbitrarily many instructions and
each instruction executes a fresh search of the restored script.
The two 24-bit scripts encode to the following words.

```text
stop   10101111001 1 111110111010
grow   10101111001 0 111110111010
```

Only slot 11 in each copy changes. The encoded current and original bit
of that slot change together. Both programs have identical surrounding
controller words. At the binary Track layer, each changed frame has
65,536 padding zeros split before and after the same substitution
payload. Within these two frames, the payload offsets change from
25 to 16 and from 37 to 28. At the cyclic-tag layer, each binary bit
is encoded by eight bits, so the translations are 72 places. The
total length and the three intervening or exterior regions are fixed.
The claim concerns two changed frames. It does not assert a one-site
edit of the Rule 30 row.

`Rule30.DoubleRelayBobbinScriptFork` proves the factorization
(`Fork.paired`, `translated`, `literal`), the common countdown and
unbounded growth (`common`, `jump`, `later`), and the opposite outcomes
for the fixed cyclic-tag table and the moving Rule 30 observation
(`fixed`, `moving`, `pair`). The latter observation uses the existing
moving decoder. A stationary alarm remains separate.

## Independent packed replay

```sh
python3 -m research double_relay_bobbin_script_deck --fork stop --x 0 --y 0 --passes 69
python3 -m research double_relay_bobbin_script_deck --fork grow --x 0 --y 0 --passes 69
python3 -B -m unittest discover -s tests -p test_double_relay_bobbin_script_deck.py
```

The replay starts from the packed binary input. Each step selects
from the common substitution word using the preceding binary tape.
Decoded script labels and register values are observations, never
inputs to the next step. Repeated subtrees keep very large words
practical. For X and Y both zero the two inputs each have
901,961,752,576 Track bits. The replay reaches the following checkpoints.

| Branch | Controller rounds | Binary sweeps | Result |
|---|---:|---:|---|
| both | 0 | 0 | label 3, X=0, Y=0 |
| both | 59 | 899 | label 0, X=0, Y=0 |
| stop | 64 | 2156 | empty after draining the padding |
| grow | 69 | 1052 | label 0, X=1, Y=0 |

These counts come from the symbolic replay. The proofs establish the
outcome for all X and Y independently of these finite example counts.
