# A generated bit selects a later write

Use the [counter layout](PrimeSwitchReplay.md) with header 2204233.
Two initial payloads, 41107 and 41619, differ only at payload index 9.
The same higher data starts at index 13 in both. The earlier work cell,
selector and two counters also start identically.

| Command | Tick | Payload 41107 | Payload 41619 |
|---|---:|---|---|
| 14 | 172,032 | Index 9 holds 1 | Index 9 holds 0 |
| 30 | 368,640 | Index 9 holds 0, index 13 holds 0 | Index 9 holds 1, index 13 holds 0 |
| 62 | 761,856 | Index 13 holds 0 | Index 13 holds 1 |

The first operation complements index 9. The second holds or flips
index 13 according to the new bit. Both start that second operation
with the same target value. Payload index $j$ means physical site
$t-37-j$ at tick $t$. The two full Rule 30 light cones were checked
independently of the moving-frame search. No cell changes were imposed
between observations. This comparison does not isolate the path of
influence inside the light cone.

## Compiling two writes

On the reference row with payload 19, compare command zero with commands
16, 32, 64 and 128. The first differences are at indices 7, 9, 13 and
14. These are the first four ranks used in the search. Following them
at successively doubled intervals gives the writes above.

For a two-write program, use the following low 13 bits and append any
of the tested higher words. The first column concerns index 9 between
commands 14 and 30. The second concerns index 13 between 30 and 62.

| First | Second | Low 13 bits as a number |
|---|---|---:|
| Hold | Hold | 3603 |
| Flip | Hold | 2195 |
| Hold | Flip | 19 |
| Flip | Flip | 6803 |

The [compiler](bobbin_logic_return_tail_prime_epoch_switch_chain.py)
searches the four reference phases before loading the row. It extracts
a prefix for each requested pair. The one-cell comparison above uses
other valid prefixes found by varying one initial bit.

The [generic register lemma](../../../Rule30/BobbinLogicTailPrimeEpochSwitchChain.lean)
explains the search assuming ranks that complement every $2^i$ visits.
The signed gates are indexed by earlier decisions. The numerical
checks here cover both directions through three writes with higher
words 0 and 5. They show a finite schedule, with no demonstration of
a general instruction selector or halt signal.

~~~sh
make orbit_fast
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_chain 2 --physical 1
RULE30_PRIME_SWITCH=1 python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_chain
~~~
