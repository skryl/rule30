# One receiver and one launch date for both live queues

The [Collision](../collision/README.md) program has two productive
runs. One emits `0110` and repeatedly doubles its train of flags.
The other rewrites `0001` forever. An early pair of real high taps
destroys the first traveling signal. A regenerated high later
crosses the same site and reaches a fixed receiver.

[Unison](../../../Rule30/QueueDialUnisonResult.lean) gives **both runs the same
physical launch site and tick**, after any chosen positive number
of doublings. The entire half-line west of the head is identical
on the two runs then. The actual head is their first differing cell.
The stencil watching sites 0 and 1 is always on.

## The matching dates

Write d ≥ 1 for the number of complete doublings. Read the early
pair at command 5 and the later head at J = 4·2ᵈ+2. For each input
b, let kᵦ and eᵦ be the two elapsed costs in units of 512 ticks.
Both are odd and Dᵦ = (eᵦ−kᵦ)/32 is odd. Odd clock dilations preserve
the rank flips, so there are two options.

| Mode | Dilation on b | Command zero | Common late tick T |
| --- | --- | --- | --- |
| Late only | e₁₋ᵦ | 0 | 512 e₀ e₁ |
| Both dates | D₁₋ᵦ | 512 Dᵦ k₁₋ᵦ | B + 512·32 D₀ D₁ |

In the second mode command 5 occurs on both runs at
B = 512 (D₁ k₀ + D₀ k₁). The actual collision occurs two ticks
later on the marked run. Its two high taps are three sites apart.
In the first mode both executions start at tick zero.

There is a reason to vary the clocks. At a common stride and
start, **distinct equal-length Binary inputs cannot agree on
any command date once the initial symbols have all been popped**.
The initial age difference has magnitude less than 2^(k+1) for
such a command k. The difference of ages at k is divisible by
2^(k+1). Equal elapsed times would force equality of the initial
ages. Conversely, the gap between any two live commands i < j is
2ⁱ times an odd integer in elapsed units. Hence any two live
histories allow matching two selected dates by odd dilations
and initial offsets. [These general facts](../../../Rule30/QueueDialUnisonDates.lean)
concern command timing only.

## Where the signal comes from

The [assembler](../../../Rule30/QueueDialUnisonMount.lean) uses the earlier
taps and a carrier calibrated against a hypothetical singleton
zero at J. It attaches the same input-free receiver template to
both arms. Rule 30 evolution supplies the late bit. The
[clock](../../../Rule30/QueueDialUnisonClock.lean) keeps the full queue
on the same orbit, including after the read.

Let F = T+1, L = T+F+1+u for arbitrary u ≥ 0, and R = 41L+31+F.
At T+t the two rows agree strictly west of R−t for all t ≥ 0.
Their bits at R−t differ through t = F, including the final
inversion at contact. Toggling just the head at (T,R) in a
separate experiment exchanges the whole region through R−t
at every subsequent tick.

At T+F+72+129L the marked run first shows **01 at sites 0 and 1**.
It breaks the 13-tick rhythm at site zero one tick later.
The unmarked run stays silent forever. The single diagnostic
edit prevents all reports on the marked arm and produces a
report on the unmarked arm. All ordinary ticks from the initial
row are covered.

The initial patches may differ widely. Rates and offsets use
the two known source histories, and the doubling count is chosen
when constructing the patch. Unknown future flag times and
general cyclic tag programs remain open.

## Verification

```sh
lake build Rule30.QueueDialUnisonDates
python3 -m unittest discover -s tests -p test_queue_dial_unison.py
python3 -m research queue_dial_unison
```

At d = 1 with both dates matched the early read is at tick
38,381,727,744 and the launch at 719,590,748,160. In each arm
681,209,020,406 ticks of flight reach the earlier collision
site. The replay checks the local encounter, the calibrated
moving rank by periodicity, the first 72 ticks of western
agreement and the 360-bit flight by cycle detection. It uses
two links for the final receiver check. The full distances,
all-time agreement region and quiet case are proved in Lean.
