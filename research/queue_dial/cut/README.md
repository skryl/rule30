# Exact appointment selection needs unbounded memory

The [Prism scheduler](../prism/README.md) has finitely many types of
travelling markers. Their positions can encode unbounded information.
For the [Tint packet stream](../tint/README.md), **no finite-state
reader can select precisely those command dates**, even for the one
raw word `10000` on the fixed five-appendant Penta table.

The reader may start in any state. It may ignore an arbitrary finite
warmup and output each appointment after any fixed lag. The theorem
requires every appointment and forbids additional ones. It gives no
obstruction to a reader that only reports halting, to other observation
streams, or to alternative encodings.

## Why two futures force different states

Consider any low command with zero-based index n and age E. At each
k < n, cut the stream just after the packet at

```
Cₖ = E − Dₖ        Dₖ = M · 8ᵏ
```

M is the first setup age. [Gap](../../../Rule30/QueueDialCutGap.lean)
proves that all these cuts occur strictly after the preceding command.
For k < l < n the following packets agree at offsets 1 through 2Dₖ − 1.

* Up to Dₖ − 1, both cuts are positive multiples of Dₖ. At these
  offsets the lower powers determine the packets and first visits
  are impossible. [Prefix](../../../Rule30/QueueDialCutPrefix.lean)
  includes all blank ages in this comparison.
* At offset Dₖ, the first interval reaches E, whose packet is the
  ordinary low (0, false). The other interval has the same packet
  because Cₗ is a positive multiple of 2Dₖ. It has yet to reach E.
* The next Dₖ − 1 packets agree by the same argument as the first
  group. [Window](../../../Rule30/QueueDialCutWindow.lean) proves
  both the agreement and the different command status.

Any deterministic reader in the same state at both cuts would make
the same decision about these two dates. This is impossible even for
a lag shorter than Dₖ. [Gate](../../../Rule30/QueueDialCutGate.lean)
formalizes this argument. With no lag or warmup, a reader needs at
least n distinct states **within that single command**.

## A fixed witness

The raw Penta word `10000` returns every five commands. Phase zero
appends another `10000`, then the four lows append nothing. Thus a
low occurs at every index 5m + 1. [Result](../../../Rule30/QueueDialCutResult.lean)
proves that a device with N states, lag L and warmup W requires
n ≤ N + max(L, W) for each such index. The indices are unbounded.
The witness is a raw input.

```sh
lake build Rule30.QueueDialCutResult
python3 -m unittest tests.python.queue_dial.test_queue_dial_cut
```

The tests use the proved packet formula at small normalized scales
and a direct tag interpreter. They check entire overlapping windows
for selected pairs of cuts. No physical orbit simulation is needed
for these checks.
