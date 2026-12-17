# One input bit selects an exact successor queue

This is a result about the five-rule cyclic tag system itself. A
state records the write phase and the positions of the remaining
ones modulo five. Choose two finite states and a delay t. Two binary
tapes differing at one site hold the alternatives during the delay.
After `t + 8` complete sweeps the live state equals the selected
one, including the entire queue. Subsequent sweeps follow its orbit.
The initial tape drains exactly when the selected continuation drains.

The [timed construction](../../../Rule30/BobbinLogicMemoryResult.lean)
prepares the delay. In a second construction a [repeated block](../../../Rule30/BobbinLogicMemoryAutomatic.lean)
supplies the timing. For block counts `5^k` the first four verified
release dates are 0, 1, 6 and 7. The [alternatives](../../../Rule30/BobbinLogicMemoryExamples.lean)
leave open whether every level eventually releases or some level locks
permanently.

The [replay](bobbin_logic_memory.py) expands the binary words using
only the original rules. The tests check both successors, the position
of the one differing bit, an empty successor, and a bounded release
search. Search failure by a finite deadline cannot show a permanent lock.

```sh
lake build Rule30.BobbinLogicMemoryExamples
python3 -m unittest tests.python.bobbin.test_bobbin_logic_memory
```

The phase and queue here are source data. A general universal compiler
for these five rules and a Rule 30 realization of this switch remain open.
