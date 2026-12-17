# How much memory does the neighboring column cost?

[Bank](../bank/README.md) reads one fixed raw site and recovers the next
site to its east before tracking the Queue. The recovery register grows as
the orbit runs. Can a smaller machine recover the same raw measurements?
`Rule30.TrackQuorumBankGrowth` gives three lower bounds.

* At tick `T` there must be at least `T+1` possible memories. This holds
  for **any** initial eastern half-line.
* At one common tick `1 − tap(3n)` the memories on ordinary Queue rows
  determine the first `n` input symbols, including where the word ends
  if it is shorter. Even just the length-`n` rows need at least `2^n`
  memories at that tick. The bound is exponential in word length. No
  linear relationship between this tick and word length is assumed.
* For either universal compiler, the number of memories in use at the
  same tick is unbounded even among **diverging two-counter inputs**.
  One fixed diverging program with different initial counters suffices.

## Scope

In `Rule30.TrackQuorum.Bank.Cost`, a `Meter` observes site 0 every tick.
It has a fixed initial state. Its transitions and output may depend
on absolute time. The memory at tick `T` has seen the samples at dates
`0,...,T−1`. The output at `t+lag` also sees that tick's raw sample and
must equal site 1 at tick `t`. Any fixed nonnegative lag is allowed.

`Exact` requires correctness under every finite initial edit at sites
`i ≤ 0`, with the eastern half-line fixed. Bank's reconstruction has this
property for the common Queue header. The second and third lower bounds
count memories reached on genuine unedited installations. The proof still
uses correctness on edits to distinguish those memories. A receiver
promised only legal inputs might exploit that promise. A direct halt
detector might bypass recovering site 1 entirely. These results leave
both possibilities open.

## How the proofs work

1. `TrackQuorumBankPatch.force` uses the extreme right edge of a
   perturbation. At tick `t`, the bit at `t−d` depends bijectively on the
   initial bit at `−d` once everything to its east is fixed. Working in
   increasing order of `d` programs one sample on each selected ray.
   `load` prescribes the block `1,...,T` at tick `T` and any finite future
   at site 0, starting that same tick.
2. `TrackQuorumBankCost.growing` places a lone high at depth `d+1` in
   the block, or leaves the block empty for `d = T`. Under common zero
   observations from tick `T` onward, the first high at site 1 occurs
   after `d` ticks for `d < T`. The empty block stays low for at least
   `T` ticks. Distinct answers on a common continuation require distinct
   memories. Only `2T+lag` possible initial edit sites are needed here.
3. `TrackQuorumBankCross.east` shows that equal memories at `T` force
   equality far beyond the neighboring column. At site `j ≥ 1`, tick
   `t ≥ T+j−1`, equality follows if site 0 agrees from `T` through
   `t−j`. For the inductive step, a fresh site-0 bit forces the center
   of a Rule 30 neighborhood low while leaving its eastern neighbor
   unchanged. The local update then reveals the eastern bit by XOR.
   In particular `ray` forces equal moving samples at site `1+k`, tick
   `T+k`, without any further assumptions on site 0. If site 0 also
   agrees at `T`, `pair` adds site `k` at every such tick.
4. `TrackQuorumBankRecover.recover` places that first ray exactly at
   tap `3n` by choosing `T = 1 − tap(3n)`. At future multiples of the
   panel period it shows a phase word whose cyclic shifts distinguish
   launch addresses modulo `2^(3n+1)`. The Queue encoding makes that
   residue the launch address of the first `n` input symbols. Thus the
   memories already distinguish these prefixes. `exponential` counts
   them using all binary strings of length `n`.
5. `TrackQuorumBankGrowth.fixed` and `twin` use the program
   `incY, decY 0` with varying initial X and zero Y. It never terminates,
   and the compiled Queue lengths are unbounded. Choose finitely many
   different lengths and one tick at which the whole of every selected
   word is determined by memory.

## Independent checks

```sh
python -m unittest discover -s tests -p 'test_track_quorum_cost.py'
python -m research track_quorum_cost
```

The unit tests compare the loader and pulse timings with scalar light
cones. For the Queue program with one production `0`, words of lengths
0, 1 and 2 give respectively 1, 2 and 4 distinct registers and moving
sample words at ticks 16, 26 and 35.

The last experiment starts with an eastern half-line whose only high
is at site 1. At tick `T` the rightmost high is at `T+1`. The loader
can choose sites 1 through `T` arbitrarily while keeping site 0 low.
The first 128 moving pairs distinguish all 16,384 profiles for `T = 14`.
By `pair`, each distinction requires different memory. Separation of all
profiles for arbitrary `T` is an open question here.
