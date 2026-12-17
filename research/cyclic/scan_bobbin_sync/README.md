# An absolute command for generated Bobbin inputs

The [Boolean compiler](../scan_bobbin_circuit/README.md) generates a
literal output record for each computed bit. Its sweep count is fixed.
The synchronized variant also fixes the **absolute command number**.

For any finite vector of Boolean functions there is a board of five-bit
input slots and a time t. For **every assignment**, the queue at t is
exactly its output in the [marked representation](../scan_bobbin_clock/README.md).
The rule phase at t is zero. For m outputs, at t + 15m + (m mod 5)
the full queue equals the desired Bobbin run after its first m commands.
Every later command agrees.

A single marker now gives a fixed-time switch. For any formula the
entire queue at t can be made identical across assignments except at
index 64, which contains the result. On false the first empty queue
is at t + 3620. On true, all raw queues repeat with lag 850 from
t + 1800. This compares ordinary source runs with no intervention.

## Timing a gate

The charge for k sweeps is the sum of the lengths of the k generated
binary words. It excludes the original input and includes the last
generated word. For neutral components charges add both in series
and in parallel. The time to the next boundary is input length plus
charge. The board computes its charge from constants and its layout,
without reading any input.

At each four-sweep gate, the old AND or NOR template is between
`31033114000033` and `3342200222333`. Its result remains an empty
list of ones or a single residue 3. Additional rows beside that gate
produce no surviving ones. They absorb the input-dependent timing
differences. All four intermediate cursors return to zero.

| Component charge | 00 | 01 | 10 | 11 |
|---|---:|---:|---:|---:|
| AND | 330 | 335 | 320 | 335 |
| NOR | 320 | 320 | 355 | 365 |
| Shared nonlinear correction | 1595 | 1605 | 1605 | 1605 |
| AND final correction | 90 | 75 | 90 | 75 |
| NOR final correction | 360 | 350 | 315 | 305 |
| **Balanced AND** | **2015** | **2015** | **2015** | **2015** |
| **Balanced NOR** | **2275** | **2275** | **2275** | **2275** |

The shared correction uses five copies of A AND (NOT B), five
copies with the roles swapped and an equality-dependent delay.
Even five simultaneous positives cancel in the next sweep because
five residue 3s emit no ones and return q to zero. The last correction
uses unary channels. The exact slot strings appear in
[the replay](cyclic_scan_bobbin_sync.py).

An AND template occupies 572 slots and NOR occupies 667 before
substituting children and delaying constants. Shorter branches use
AND(x,x). For maximum depth D the last two accounting sweeps prepare
the output, then one further sweep writes every marked bit. That is
4D+3 sweeps in all. As in the original finite compiler, copying and
delaying subcircuits can use exponential space. This is a finite
source-level construction with no unbounded supply of gates.

## Replay and proofs

`python3 -m research cyclic_scan_bobbin_sync` uses 1,334,960 cells to generate
AND and NOR in parallel. For all four assignments the output appears
at exactly command 1,966,350. The two bit positions are 5 and 21.
`python3 -B -m unittest discover -s tests -p test_cyclic_scan_bobbin_sync.py`
also checks a nested XOR calculation through eight sweeps.

Lean namespace `Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Sync` includes

- [Fragments](../../../Rule30/CyclicScanBobbinSyncFragments.lean) and
  [Plan](../../../Rule30/CyclicScanBobbinSyncPlan.lean) for `fires` and `lengths`.
- [Module](../../../Rule30/CyclicScanBobbinSyncModule.lean) and
  [Assemble](../../../Rule30/CyclicScanBobbinSyncAssemble.lean) for
  `transformed`, `assembled` and `installed`.
- [Uniform](../../../Rule30/CyclicScanBobbinSyncUniform.lean) for `appointment`,
  `phaseZero`, `written`, `continued`, `functions`, `singleSite` and `returns`.
