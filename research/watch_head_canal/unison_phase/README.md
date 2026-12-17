# A fixed phase cannot authenticate the translated moving alarm

For **any finite period**, a Bobbin input that runs forever can
reproduce every proposed moving observation of a halting input at
the same phase. This holds even when the detector can inspect
the whole translated future and the installation depends on width.

## A concrete 11-clock and 13-clock collision

Use [Unison](../unison/README.md) with any common clock
of period 256. Write X as 0 and Y as 1. Each input has six
records and one trailing zero.

| Input | Behavior |
| --- | --- |
| 000010 | First empty at command 77 |
| 100000 | Returns to the same nonempty state at 68 and 73 |

Let D = 33,056,565,380,087,516,467,200. For **every** tick t,
every integer site j and every future delay h, the first input
at tick t+h and site j+t equals the second at tick D+t+h
and site j+D+t. This is the same local movie in a frame sliding
east by one cell per tick. D is a multiple of 143, so both
11- and 13-phase checks agree.

[Demo](../../../Rule30/WatchHeadCanalUnisonPhaseDemo.lean) proves the first
empty time and perpetual survival directly in Lean and the identity
for every common clock q of period 256. The replay verifies the
source orbit and exact time translation algebraically.

## Scope of the general obstruction

The theorem concerns detectors with the following information.

* Choose any fixed number n of states. At each input width L,
  choose any starting state and transition function. Read the X/Y
  choices from left to right into the final state a. The transition
  function and starting state may vary arbitrarily with L.
* Choose any moving Queue clock q using L and a. Its period,
  full initial row and both tails can vary with these parameters.
  The installed row for input u is the moving frame of q after
  q.P × E(u) ticks. Here E(u) is the base-eight launch age of
  the full X/Y tape with its trailing zero.
* At any tick t, the detector receives L, a, t modulo any **fixed**
  positive m, and every value of the moving movie
  `M(t)(h,j) = run(x,t+h,j+t)` for all h ≥ 0 and all integer j.
  It can use any predicate of these arguments. Multiple fixed
  phases are covered by taking their product.

For every such choice and every lower bound d on width, there are
inputs u and v at a common width L ≥ d and with the same final
state a. Input u empties and v stays live. There is an r ≥ 0
divisible by m such that **for every t**, the entire movie of u
at t is reproduced by v at t+r. Consequently neither one report
nor arbitrarily late reports can characterize exhaustion on all
inputs. This includes the case of accepting only after the actual
empty date and permitting an arbitrary finite number of misses,
provided live controls stay silent.

The theorem leaves open a receiver at a **fixed physical site**,
a second signal whose state depends on earlier interactions, an
installation using more than a common orbit translation and the
stated finite control, and protocols using unbounded timing
information. A physically fixed station samples j that varies
with t in the displayed movie. The theorem gives the detector
only the phase of t.

## How the proof finds a collision

[Depth comparison](../../forward_loom_bobbin/depth/README.md) supplies a family of
X/Y prefixes and suffixes which empties exactly on matching depths.
[Padding](../../../Rule30/WatchHeadCanalUnisonPhasePad.lean) proves that
prefixing either operand with groups of five Xs preserves the
comparison. The two-sweep FIFO returns to the same write position
and receives no new high from the padding.

Pad many prefixes to within four records of a common width.
Track three quantities. The first is the controller state after
the prefix. The second is its width modulo five. The third is the
pair of residues modulo m of its base-eight body and its radix
multiplier. [Width](../../../Rule30/WatchHeadCanalUnisonPhaseWidth.lean)
uses a finite pigeonhole argument to obtain two different depths
with all quantities equal. The two prefix lengths are then equal,
and adding the same suffix preserves the controller state and age
residue. Match the suffix to the larger-age prefix so the positive
orbit is reproduced *later* by the live one.

[Barrier](../../../Rule30/WatchHeadCanalUnisonPhaseBarrier.lean) proves the
complete movie identity and rules out both single and recurring
reports with precisely these quantifiers.

```sh
python -m research watch_head_canal_unison_phase 143
python -m unittest discover -s tests -p test_watch_head_canal_unison_phase.py
lake build Rule30.WatchHeadCanalUnisonPhaseDemo
```
