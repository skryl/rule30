# A five-rule queue reads successive counts and preserves the remainder

A single [Bobbin](CyclerTwin.md) queue can start with an arbitrary
finite list of natural numbers. A count divisible by five consumes
two complete sweeps and reveals the next count in the same format.
A first nonzero residue of three or four switches the surviving
store to a new mode, permanently.

| Residue modulo five | Effect |
| --- | --- |
| 0 | Discard just this count and repeat the test on the suffix |
| 3 | Insert one high label before each marked position every three sweeps |
| 4 | Keep the remaining store on a two-sweep orbit |
| 1, 2 | The scan gives the next state. No permanent mode is claimed here |

For example, the [literal replay](bobbin_logic_return_cycler_twin_pulse_scan.py)
of `[5, 0, 8, 3, 1]` begins growing after six sweeps, at command
343,329. Replacing `8` by `9` puts the store into holding mode at
command 343,670. Both runs decode the same unused suffix `[3, 1]`.

## Why the suffix survives

The [scan](../../../Rule30/BobbinLogicReturnCyclerTwinPulseScan.lean)
nests two delay substitutions around the remaining queue. A separator
of five extra votes cancels modulo five. At a zero residue, removing
the two delays restores the original encoding of all the later
counts. Induction over a prefix of zero residues proves the test for
a count at any finite depth.

The [orbit theorem](../../../Rule30/BobbinLogicReturnCyclerTwinPulseRepeat.lean)
starts from the original binary queue. It identifies the exact source
configuration after the release and every subsequent whole period.
Within either mode the
[uniqueness theorem](../../../Rule30/BobbinLogicReturnCyclerTwinPulseMemory.lean)
recovers the initially loaded register parameter and the entire
unexamined list from equality of the encoded stores. In the growing
mode equality also determines the number of completed periods.

## Limits

These are theorems about the five-rule **source**. The scanner uses
an exponentially expanding initial encoding as the number of counts
increases. It consumes a finite supply of tests. Growth alone gives
no way to resume the scan using newly computed data. A [different encoding](CyclerTwinPulseReload.md) makes the new count
choose the next load. Realizing the source indefinitely in Rule 30
would be a separate obligation.

~~~sh
lake build Rule30.BobbinLogicReturnCyclerTwinPulseMemory
python3 -m research.bobbin.logic_return.bobbin_logic_return_cycler_twin_pulse_scan 5 0 8 3 1
python3 -m research.bobbin.logic_return.bobbin_logic_return_cycler_twin_pulse_scan 5 0 9 3 1
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_cycler_twin_pulse_scan
~~~
