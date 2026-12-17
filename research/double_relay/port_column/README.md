# A one-site alarm for two ordinary cyclic tag runs

Watch **site −535** from tick zero. Report whenever the last eleven
consecutive samples, oldest first, are **01010101111**. This same
test covers startup, every instruction boundary and every subsequent
tick. No phase, queue reconstruction or estimated running time enters
the detector.

Use the [Pent relay](../port/README.md) with the three appendants
**01, ε, 11**, in that order. Each step removes the first digit and
appends the current word only on a 1. The two queues below use
identical command tapes.

| Initial queue | Successive queues | Alarm completion ticks |
|---|---|---|
| 1 | 01, 1, 11, 101, 01, 1, … | None |
| 01 | 1, ε | 7,826 + 6,566n |

The inputs differ at sites 7, 9, 18 and 19. Their infinite exteriors
are identical and periodic. On input 1 the column repeats every
19,698 ticks from the beginning, while the six-step queue cycle takes
39,396 ticks. **Every** difference on input 01 is one extra high,
at 7,819 + 6,566n. Here and below n ranges over all natural numbers,
including zero.

## One initial bit or one newly written bit

Prepend a common setup instruction. Two installations now differ
only at **−2**. A low input selects 1 and remains silent. A high input
selects 01 and first reports at tick **14,392**. These are two ordinary
Rule 30 trajectories. No cell is changed during either run.

A separate causal experiment starts from the low installation. After
k full queue cycles, change **only site −301** at tick
**39,396k + 663**. Then let Rule 30 run. For k = 0 this is the setup
write. For every k ≥ 1 it is a fresh output of the cyclic computation,
produced by deleting the zero of 01. The edit changes the written
packet from 50 to 178, replacing queue 1 by 01.

| Ticks after the edit | Unedited | Edited |
|---:|---|---|
| 0 | Site −301 low | Site −301 high |
| 5,903 | Site 7 low | Site 7 high |
| 12,469 | Next queue 01 | Next queue 1 |
| 13,722 + 6,566n | Site −535 low | Site −535 high |
| 13,729 + 6,566n | No alarm | Alarm completes |

The bits at **every other tick** of site −535 agree. On all future
station returns the entire region west of −2 still agrees between
the two experiments. In particular the incoming instructions are
unchanged. The unedited high installation and the k = 0 intervention
produce exactly the same column from tick zero.

## Proof and replay

* [Command certificates](../../../Rule30/DoubleRelayPortColumnCode.lean) and
  [setup](../../../Rule30/DoubleRelayPortColumnLaunch.lean) check the loading
  bits in the kernel, including windows crossing a pass boundary.
* [Column.correct](../../../Rule30/DoubleRelayPortColumnResult.lean) proves the
  halting equivalence for every supported queue and starting rotation.
  [Column.difference](../../../Rule30/DoubleRelayPortColumnClock.lean) compares
  the two direct runs at every tick.
* [Column.signal, editDifference and intervention](../../../Rule30/DoubleRelayPortColumnEdit.lean)
  prove the physical read, command agreement, exact discrepancies and
  alarm completions for arbitrary k.

```sh
lake build Rule30.DoubleRelayPortColumnEdit
make orbit_fast preload_fast
python3 -m research double_relay_port_column --cycle 1
python3 -m unittest tests.python.double_relay.test_double_relay_port_column
```

For k = 1 the change is at tick 40,059. The first changed reading is
53,781 and the word completes at 53,788. The replay checks a finite
light cone. The Lean theorems quantify over all ticks. This family
stores the entire queue in five labels and has maximum queue length
three. Unbounded writable storage remains open.
