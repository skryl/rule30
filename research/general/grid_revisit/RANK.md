# Prefix parity steers every later round

Three independent bit strings F, G and W select a run. The first index
k where F and G are both 1 launches a westbound computation. At site
−175 its first 17-cell marker starts with the even parity bit of W
strictly before k. The bit then determines where and when the next
marker appears. Every round inverts the bit and repeats this choice.
When F and G never coincide the station stays silent forever.

## Two runs

Both runs use F = G = 01. The only input change is W[0].

| W | First marker at −175 | Leading bit | Next site | Next tick |
| --- | ---: | ---: | ---: | ---: |
| 00 | 398348 | 1 | −498 | 399219 |
| 10 | 385994 | 0 | −464 | 386899 |

```sh
make orbit_fast
python -m research.general.grid_revisit.grid_revisit_phase_delay_rank 01 01 10
python -m research.general.grid_revisit.grid_revisit_phase_delay_rank 1 1 0 --count 5 --flip
```

The replay scans every tick at −175 for either 17-cell marker. It
then samples both candidate windows and the return bit on the same
initial row. The optional diagnostic flips only the first marker's
leading cell after observing it. This exchanges the two routes for
every later decision. Normal runs perform no edits.

## How timing produces the bit

Each triple occupies 91 [rate slots](INDIRECT.md). Only the first
accepts a request. Each earlier triple takes 3094 times 32 ticks if
W is zero and 3094 times 31 ticks if W is one. The converter and
initial read sections then feed a periodic western tape. One round
occupies 12354 rays and costs 9260 ticks. Its physical displacement
of 3094 sites to the west cancels exactly one unit of accumulated
delay.

Let R count the ones in W before k. At round m = 32k − R the
register arrives at −175 at tick T = 3020 + 12354m. It began at
one and inverted m times, so its bit is one exactly when R is even.
The installer independently expands the triples. It never needs k,
R, m or T. Every finite input has the same outer periods of 210018
on the west and 1246 on the east.

## Two mutually exclusive windows

For n starting at zero, let i = −175 − 3094n and t = T + 9260n.
Let d be the raw cell at site i, tick t. Bits in the table run
from west to east. Bold words are recognized markers.

| Window | d = 1 | d = 0 |
| --- | --- | --- |
| i at t | **11101010101011101** | **01000000100101100** |
| i − 323 at t + 871 | **01000000100101100** | 01000000100101101 |
| i − 289 at t + 905 | 10001100010001100 | **11101010101011101** |

The first 16 cells in the early window agree. Its last cell at
i − 307 is exactly the complement of d. The selected marker is the
first marker at its own physical site. The other window fails the
marker test. The second read restores d at i − 612 and t + 1776.
An invert and a hold complete the round.

The intrinsic event at −175 detects existence of a match. The
parity claim uses the **first** event there. It gives no guarantee
that the other word cannot occur later. In both AVX-512 examples
above the opposite word actually occurs. For W = 00 the first zero
marker appears at tick 678614. For W = 10 the first one appears at
tick 466961. An observer waiting indefinitely for just one of the
two words therefore gets the same positive answer in both runs.

Both routes rebalance their
timing within each round. The continuation retains one bit, consumes
fresh periodic stock and moves west. It supplies neither writable
unbounded memory nor a general halt criterion.

## Proofs

- [Round recurrence and edits](../../../Rule30/GridRevisitPhaseDelayRank.lean)
- [Common infinite stock](../../../Rule30/GridRevisitPhaseDelayRankField.lean)
- [Input expansion and delay](../../../Rule30/GridRevisitPhaseDelayRankInput.lean)
- [First markers and silence](../../../Rule30/GridRevisitPhaseDelayRankRoute.lean)
- [Both windows and their controlling bit](../../../Rule30/GridRevisitPhaseDelayRankDecision.lean)
- [Replay](grid_revisit_phase_delay_rank.py) and [tests](../../../tests/python/general/test_grid_revisit_phase_delay_rank.py)

For single-cell memory and request pins with a common answer station, see [the latch](LATCH.md).
