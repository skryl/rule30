# Unit transfers with recurring reversals

Choose any two nonnegative amounts X and Y with positive total. Rule
30 transfers one unit at a time until the sender is empty. The two
amounts stay fixed while the direction reverses. Then units flow back.
A separate lap count advances after each pair of reversals, without a
bound. The whole row at each instruction has the encoding required by
the next one.

The balances **share a representation**. A conserved header holds
their sum. A countdown and a direction bit determine both amounts.
These are restricted transfers with a fixed total. There are no
independent instructions to change either amount freely.

The direction has a physical role. At every reversal a moving scan
reaches one particular cell and writes its complement. That value
controls an adjacent XOR at the following reversal. It also determines
whether the scan then continues to the lap count. With a total of five
the two taps are neighbors. The direction selects whether to complement
or keep the literal lap bit over the next interval. The lap bit in turn
acts on another arbitrary cell.

## Run it

```sh
make orbit_fast
python3 -m research watch_head_split 3 2
python3 -m research watch_head_split 3 2 --flip 0
python3 -m research watch_head_split 19 10 --commands 60
python3 -m unittest discover -s tests -p test_watch_head_split.py
```

The first example uses these logical boundaries. Each arrow indicates
the sender at the start of the next instruction.

| Tick | X | Y | Send | Lap | Event |
| ---: | ---: | ---: | --- | ---: | --- |
| 0 | 3 | 2 | X → Y | 0 | Initial balances |
| 136 | 2 | 3 | X → Y | 0 | |
| 272 | 1 | 4 | X → Y | 0 | |
| 408 | 0 | 5 | X → Y | 0 | Reverse direction |
| 816 | 0 | 5 | Y → X | 0 | Ready for return |
| 952 | 1 | 4 | Y → X | 0 | |
| 1,496 | 5 | 0 | Y → X | 0 | Reverse and advance lap |
| 1,904 | 5 | 0 | X → Y | 1 | Ready for another pass |
| 2,176 | 3 | 2 | X → Y | 1 | Full round completed |

All ordinary runs start from one finite patch on blank backgrounds.
The second command is a diagnostic. It flips the completed direction
write at tick 415, physical site 402. Every subsequent decoded
direction is opposite, with the two amounts exchanged and their sum
unchanged. At tick 1,496 the adjacent XOR now toggles its target.
The ordinary run keeps that bit on this tick's operation. The
comparison makes no assumption about the altered lap count.

## The recurring zero test

A ray j occupies site t+j at tick t. Choose a width k ≥ 1 with
S = X+Y less than M = 2^k. At every launch rays 0 through k+1 show
a 1, the k bits of S least significant first, and a 1. Higher rays
are blank. The launch interval P is M(2M+1) ticks.

Start with this header alone. At launch n+1 of this reference orbit,
translate back into ray coordinates. The resulting row encodes rank n.
It is computable by advancing P(n+1) ticks. Its occupied interval has
endpoints −2P(n+1) and k+1. One further launch gives the exact row for
rank n+1. The [encoder](watch_head_split.py) uses this preparation only
for the initial state.

Write the rank in two parts.

```text
A = M − 1 − (n mod M)
B = floor(n / M)

A' = A − 1 modulo M
B' = B + [A = 0]
```

The initial words A and B are independent. B can grow indefinitely.
The [nearest-one scan](../contact/README.md) realizes the branch.
Let D(i) be the nearest distance to a one below the source at time
P·2^i of the header alone. These distances increase strictly. At a
launch, A = 0 exactly when the D(k)−1 cells between the header and
ray −D(k) are all zero. Exactly then the scan reaches this ray. The
scan tests each successive pair on a left-moving path. It stops at
the first obstruction. The zero test is this physical path or,
equivalently, a contiguous word at launch.

On a hit, the direction tap at −D(k) holds Q = 1 − (B mod 2). It
toggles at delay ⌈D(k)/2⌉. Its next visit reads precisely that write,
even though intermediate values can change. The present Q also acts
on the adjacent lower cell in the first tick of this launch. That cell
is XORed with Q. When Q is zero the scan goes on to D(k+1), where the
lap count starts.

The header already returns in M ticks. Multiplying a launch interval
by an odd number leaves every D(i) unchanged. Choosing 2M+1 ensures
that even the D(k+1) write, when enabled, finishes before the next
launch. Both the low word and any requested number of high bits can
be decoded from a finite list of taps on one launch row.

## From countdown to transfer

Set B = 2·lap + direction, with direction zero for X → Y. The sender
holds min(S,A) and the recipient holds the rest. To initialize, set
A equal to the sending amount. The chosen rank is M−1−A + M·B.

* When A is positive and at most S, the next launch transfers one unit.
* At zero the next launch reverses direction. A becomes M−1. The
  balances stay fixed. If the direction was one, the lap advances.
* While A exceeds S, both balances stay fixed. A falls to S and
  transfers resume. A reversal including this padding takes M−S
  launches. With S = M−1 each instruction takes exactly one launch.

There is no external hold or trigger. The [clock proof](../../../Rule30/WatchHeadSplitCycle.lean)
identifies the full row after each instruction, including all padding.
At every multiple of 2MP ticks the starting balances and direction
are restored and the lap has increased once per full round.

## The physical pair of taps

For any width, let Y₀ be the raw bit at −D(k+1) at a reversal.
One reversal interval later, after MP ticks, the two raw bits obey

```text
Q'  = NOT Q
Y₀' = Y₀ XOR Q XOR c
```

Here c is the value at −D(k+1) after MP ticks from the header alone.
The target and all lower cells can be arbitrary. The intervening
strip above the target has a known form for each Q. Two intervals
restore this whole strip and toggle the target.

For S = 5 and k = 3 the taps are rays −13 and −14, the strip between
them is empty and c = 1. All choices of Q, Y₀ and the next cell Z
are independent, with zeros on rays −12 through −1 and header
`11011` at 0 through 4. At the first launch with Q = 0 the following
statements hold for arbitrary lower data.

| Relative tick | Raw observation |
| ---: | --- |
| 7 | Q becomes 1 and Y₀ is complemented. |
| 1,088 | The written values are visible on the same rays. |
| 2,176 | Q is zero again. The previous written Y₀ is still the value read here. |
| 2,177 | Z becomes its value at 2,176 XOR that written bit. |

Two single-site tests distinguish the effects. Change only the Q
write at tick 7. The new bit selects the lap update from tick 1,088
to 2,176. Change only the Y₀ write at tick 7 instead. Its replacement
reappears at tick 2,176 and selects the following XOR on Z.

## Proof and limits

Import [WatchHeadSplitExample](../../../Rule30/WatchHeadSplitExample.lean).
The namespace is `Rule30.HeadSplit`.

| Modules | Main results |
| --- | --- |
| [Split](../../../Rule30/WatchHeadSplit.lean) and [Pulse](../../../Rule30/WatchHeadSplitPulse.lean) | `step`, `serial`, `flag_iff`, `first`, `deep`, `second` and `next_action` |
| [Edit](../../../Rule30/WatchHeadSplitEdit.lean) and [Address](../../../Rule30/WatchHeadSplitAddress.lean) | `repeat_gate`, `physical`, `opposite` |
| [Header](../../../Rule30/WatchHeadSplitHeader.lean) and [Transfer](../../../Rule30/WatchHeadSplitTransfer.lean) | `same_distance`, `early`, `finite`, `read_exact`, `lap_count`, `transition`, `on_row` |
| [Cycle](../../../Rule30/WatchHeadSplitCycle.lean) and [Walk](../../../Rule30/WatchHeadSplitWalk.lean) | `recovered`, `sensor`, `execute`, `simulation`, `round`, `unbounded`, `first_leg` |
| [Signal](../../../Rule30/WatchHeadSplitSignal.lean) and [Latch](../../../Rule30/WatchHeadSplitLatch.lean) | `reversal`, `returned`, `single_change`, `Wired.step`, `wired`, `adjacent`, `Wired.double` |
| [Example](../../../Rule30/WatchHeadSplitExample.lean) | `ray3`, `ray4`, `example_bias`, `tap_pair`, `consume`, `select_again`, `use_again` |

The [tests](../../../tests/python/watch_head/test_watch_head_split.py) check the decoded launches,
physical scan, arbitrary local payloads, both diagnostic writes and
whole small rows. Native AVX-512 replay followed the five-bit case
through tick 133,120.

The physical zero test has width depending on the chosen encoding.
The directions alternate, and the entire ordinary state has a single
increasing rank once the header is fixed. A general program still
needs a way to branch on the growing count and control independent
memory. This construction does not prove universality.
