# A generated borrow chooses a live cyclic-tag append

Two raw cells at **54** and **57** control a choice between appending
01 and appending nothing. Rule 30 computes the borrow at **(tick 4,
site 53)**. The [Holly register](../../hidden_tile/holly_six/README.md) reads its
value again at site 4 on tick 69,632. A single change at the earlier
write reverses the later choice, the exhaustion result and one
specified high per turn at site −850.

[TagRelay.experiment](../../../Rule30/TagRelayInstall.lean) covers all four
input combinations, both continuations and every tick. The inputs
share one finite installation with a common periodic western tail and
a blank eastern tail. The program repeats ε, 01, ε, 011, 001, 11.
The same program serves all inputs.

## How the bit travels

Use the usual integer order of sites, with the lowest site as the
low bit of each packed word. Let A and B be the initial bits at 54
and 57. The 13 cells at 46 through 58 hold 155 + 256 A + 2048 B.
The two pins are the only variable cells. The local proof also
allows any continuation east of 58.

| Tick | Sites | Physical contents |
| ---: | --- | --- |
| 1 | 54, 55, 56 | ¬A, A, B |
| 2 | 55 | ¬q, where q = (¬A) ∧ B is the borrow in A − B |
| 3 | 54, 55 | ¬q, 1 |
| 4 | 42 through 54 | 5016 + 2048 q, with q at 53 and a true guard at 54 |
| 95 | 4, 6, 7 | 0, ¬q, 1 |
| 69,632 | 4 | q, the complemented next head |
| 139,169 | 4, 6, 7 | 0, 0, ¬q |

[Socket.launch](../../../Rule30/TagRelayGate.lean) works with the guarded
bit interface used by [Double Relay](../../double_relay/guard/README.md).
It takes arbitrary material east of site 54. The eleven lower sites
42 through 52 hold 920. Seven common spin commands recover the
register and its entire remaining western tape. The earlier four
ticks occupy the end of an eighth spin. This placement makes the
quiet clock repeat from tick zero.

Holly inverts the first queue digit and uses a final 1 to determine
length. In this convention the tick-95 register contains 111 or
101. The first pop consumes the common head. The next pop reads
the calculated bit and selects the number of digits written.

| q | Tick 95 | Tick 69,632 | Second append | Tick 139,169 | Tick 208,706 |
| ---: | --- | --- | --- | --- | --- |
| 0 | 111 | 11 | 01 | 101 | 01 |
| 1 | 101 | 01 | ε | 1 | ε |

## Causal comparison and fixed alarm

[Track.append](../../../Rule30/TagRelayOrbit.lean) relates the variable-length
write to the actual value at site 4. Compare the ordinary trajectory
with changing site 53 alone on tick 4, then resuming ordinary
evolution. The observation at the intervention tick in the Python
sampler is taken before the change. At later ticks use the opposite
row in the table. No new input, commands or acknowledgments enter
the run.

* The q = 0 branch has a period-417,222 column at site −850 from
  tick zero. Neither Holly alarm occurs.
* The q = 1 branch first shows the spatial word on tick 209,671.
  The same tick starts the 18,080-sample vertical word. Both events
  recur every 69,537 ticks. Their recognition uses no phase input.
* The two sensor columns differ **exactly** on ticks
  209,997 + 69,537 n for nonnegative n. The halting branch removes
  a high each time. [Clock](../../../Rule30/TagRelayClock.lean) checks the
  prehistory and [Install](../../../Rule30/TagRelayInstall.lean) proves the
  all-time comparison.

## Reproduction

```sh
make preload_fast orbit_fast
lake build Rule30.TagRelayInstall
python3 -m research tag_relay
python3 -m unittest discover -s tests -p test_tag_relay.py -v
```

The [replay](tag_relay.py) builds the same finite portion of the
western program before either input pin is selected. It samples
the complete column through four turns and checks every complete
vertical window. [Tests](../../../tests/python/tag_relay/test_tag_relay.py) also compare the
separate natural halting input to the single-site intervention.

The generated bit enters once at startup. The later appends, reads
and shifts happen on the fixed Holly register. Capacity stays at
three digits. This example does not supply unbounded writable storage
or a simulation of arbitrary cyclic tag systems.
