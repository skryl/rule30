# An independently written letter chooses its delivery rank

Use the cyclic tag program `(100,0,110)`. Choose any positive n and
n independent input letters, each `100` or `001`. A finite patch on
[period-15 stock](../solo_fence_reef/README.md)
reads each letter and writes its three-bit appendant at actual Rule 30
cells. One layout puts these operations in strict chronological order.
The other performs them in parallel with linear total width.

At **site 2**, look for two consecutive highs on **every tick**.
They first occur when the receiver takes the middle bit of the first
generated `110`. If there is no such letter they never occur.
**Site 0** sees its first pair of consecutive lows one tick later.
Neither test needs the length, the rank or a starting clock phase.

This is an iff-halting test on the subfamily with at most one `001`.
On the full independent family it detects the first generated `110`.
Later commands can keep that computation alive indefinitely.

## Source and rank

Number letters, commands and ticks from zero. Each `100` sends a
fresh `100` from its leading high. Each `001` sends a fresh `110`
from its trailing high. At command `3n` all n appendants, in order,
are the entire pending word. Suppose i is the first index with
`001`. Earlier `100` letters in the second pass simply rotate.
The exceptional sender at command `3i+2` has queue length `3n−2`.
Its appendant's middle bit therefore reaches the head at

    3i + 2 + (3n − 2) + 1 = 3(n+i) + 1.

Every i from 0 through n−1 is available on the same bank. Choices
after i cannot change the first delivery. The proof identifies all
earlier generated triples on the receiver and all n initial reads
and writes in their local execution regions.

With just one exceptional sender, the `110` puts one extra zero
after its usual `100`. The n pending `100` triples rotate past
that zero, which then shifts the phase. Each of the n subsequent
triples emits just one zero. Those n zeros drain without writing.
First exhaustion occurs at command `10n+3i+4`. With no exception
the source keeps reproducing `100` and the row is pure stock forever.

Multiple exceptions break this implication. Mask `101` selects the
source `001100001`. It reaches `100` in phase 2 after 35 commands.
In this phase, `100` emits `110` and `110` emits `110100`.
Giving those two letters weights one and two, respectively, shows
the pending weight increases by one every three commands. The source
never empties. The parallel row still reports at ticks 244 and 245.

## What the row stores

The stock is `010110100111100`, repeated in order from site zero.
Choose spacing parameter g = 2 for parallel execution, or g = 2n
for ordered execution. At each of the n positions

    Dᵢ = 15g(n+i+1)

assign the independently chosen operands u,v to sites Dᵢ+2 and Dᵢ+3.
Every other site stays stock. The four-tick gate writes
`q = u OR (!v)` at Dᵢ+2. The direct version takes u = 0 and v = !q,
so one freely editable input cell changes the letter. There is no
preparation depending on the index of the first high.

For an individual slot put k = 1 in parallel, or k = 2i+1 in order.
Write d = Dᵢ−3k and t = 4+6k. These are physical samples in
increasing time order.

| Event | First cell | Second cell | Third cell | Value |
|---|---|---|---|---|
| Read | (t−2,d+3) | (t−1,d−1) | (t,d+2) | `(!q)0q` |
| Write | (t+4,d−3) | (t+6,d−1) | (t+7,d−3) | `1q0` |

Each cell is given as (tick, site). In the ordered layout the read
uses ticks 12i+8 through 12i+10. The write uses 12i+14, 12i+16 and
12i+17. The next read starts at 12i+20. The lower end of the required
initial interval is Dᵢ−9k−14. Spacing keeps it strictly above every
earlier operand. This accounts for the larger ordered patch.

## How one write reaches the station

For the first active letter, its western field is stock before
launch. At tick 4+r·6 the gate's bit is at Dᵢ−3r+2. The same
interface recurs with everything east of this bit free. In
particular the middle bit of the fresh three-bit write is the next
relay's actual input. No pulses or edits are supplied during a run.

Put T(j) = 4+30g(j+1). The fixed sender register at 15gn+2 sees its
first `11` at T(i). The fixed receiver at 2 sees its first `11` at
T(n+i). Site 0 first sees `00` at T(n+i)+1. These are the starts
of the pairs. Both registers also have three-sample readings through
the first exception. For every j ≤ i the sender uses the read pattern
in the table with d = 15gn and t = T(j). The receiver uses the
three positions (T(n+j)−2,0), (T(n+j),2), (T(n+j)+1,0).
They give the actual input and generated letters at indices j and
n+j. The rank formulas describe the outcomes of a continuous scan.

A separate diagnostic can set the freshly written middle cell to
either value, leaving all other cells untouched. The receiver reads
the changed triple at that letter's address, and the new value
determines both reports there. This also works on an earlier neutral
letter, which then wins the race. The proof excludes earlier hits
through the two verdicts. Clearing a high need not silence later
ticks. The full independent execution of all initially issued
letters is proved on the unedited run.

## Replay

```sh
python3 -m research double_relay_bobbin_track_solo_fence_reef_letter 0010
python3 -m research double_relay_bobbin_track_solo_fence_reef_letter 0010 --edit 2
python3 -m research double_relay_bobbin_track_solo_fence_reef_letter 0010 --edit 1
python3 -m research double_relay_bobbin_track_solo_fence_reef_letter 101 --parallel
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_solo_fence_reef_letter.py'
```

Mask `0010` writes `100 100 110 100`. Its exceptional sender and
generated command ranks are 8 and 19. The sender and receiver
reports start at ticks 724 and 1684. The low pair starts at 1685.
Toggling the generated cell at tick 40, site 824, changes the target
word to `100` and delays the observed low pair to 1690 in this
example. Toggling only tick 28, site 710 instead activates the
earlier letter and gives the low pair at 1445.

## Proof map

Import `Rule30.DoubleRelayBobbinTrackSoloFenceReefLetterGrowth`
under `Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef`.

* `Door.At.step`, `Door.At.hear` and `Door.At.gap` verify the
  six-tick interface and all intervening samples.
* `Letter.drains`, `Letter.infinite`, `Letter.Array.sweep` and
  `Letter.Array.address` give the source arguments.
* In `Letter.Array`, use `parallel`, `serial`, `routed`, `shared`,
  `first`, `edit` and `replaceWrite` for the physical coupling.
  `detected` and `sensor` characterize arbitrary inputs. `halt`
  gives the one-mark equivalence. `positive` and `grows` cover the
  two-mark counterexample.

The physical coupling ends at the first generated middle high.
It does not simulate all later sweeps on general input. The proof
does not require retaining earlier answers in an external decoder.

### A separate property of the moving wake

[Wake.distinct](../../../Rule30/DoubleRelayBobbinTrackSoloFenceReefWake.lean)
is independent of the tag interpretation. Once the cap `001` is
present at d with its western stock, follow it three sites west
every six ticks. For any N, every N+1 consecutive snapshots starting
at that cap, of width 2^(12N)+9N+1, are pairwise distinct. This holds
for arbitrary eastern material and every starting epoch.

If the same window recurred after p steps, compare the 12p-site
blocks beginning just behind the cap. Two agree by counting.
Under the putative recurrence, Rule 30's left permutivity propagates
this equality one site west at a time. Repeating the resulting
spatial period fifteen times forces the altered cell at d+1 to equal
a western stock cell of the same phase, a contradiction. This
bounds recurrence in a growing aperture. It supplies no fixed
finite tap with a proved nonperiodic trace.
