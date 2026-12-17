# Three independent bits repeat at the Drum pins

The same Rule 30 orbit carries three independently selectable
bits indefinitely. Consecutive 39-tick blocks show a, b, c, a,
b, c, and so on. Each block shows a complement seven ticks
after the input and a copy of the input one tick later.

The late copy has an important limitation. **Flipping it at any
one block leaves every future early bit unchanged.** The
[diagnostic theorem](../../../Rule30/MovingReelThreadTrioAffine.lean)
proves this for all eight starting triples, at all distances.
[Thread Pair](../thread_pair/README.md) has only two slots,
but flipping a late bit there changes the corresponding future
inputs.

## Launch and pins

Supply three literal bits p, q, r at sites −1, 2, 3.
The 21 cells starting at −1 are
`0x10af86 + p + 8q + 16r`, low bit west. Sites 20 and above
are blank. The common [western field](../../../Rule30/MovingReelThreadTrio.lean)
is eventually periodic. In the frame anchored at 0 the
18 cells at −19 through −2 are `0x3ef8b`. Site −20 has trace
`0x2df3f5f3ff` over the next 39 ticks, low bit first. On every
tick where it is low the next site agrees with `0x1008000800`.
The frame shifts 18 sites west each block.

[Loading](../../../Rule30/MovingReelThreadTrioLoad.lean) takes nine blocks.
The three input cells select the circulating triple bijectively.

| pqr | abc | pqr | abc |
| --- | --- | --- | --- |
| 000 | 101 | 001 | 001 |
| 100 | 000 | 101 | 100 |
| 010 | 110 | 011 | 111 |
| 110 | 010 | 111 | 011 |

For n ≥ 0 set T = 386 + 39n and X = −133 − 18n. Let u be
a, b or c according as n modulo 3 is 0, 1 or 2.

| Tick | Site | Value |
| --- | --- | --- |
| T | X−1 | u |
| T+7 | X | NOT u |
| T+8 | X−1 | u |
| T+117 | X−55 | u |

[The orbit theorem](../../../Rule30/MovingReelThreadTrioLine.lean) proves
these readings from the finite input. The timing and spacing
agree with [Drum](../../penta/drum/README.md). No interpreter is installed here.

## Why the readings repeat

Eight 53-cell words encode the logical triples. Each 39-tick
[step](../../../Rule30/MovingReelThreadTrioStep.lean) restores the entire
western field and rotates abc to bca. The [certificate](../../../Rule30/MovingReelThreadTrioGate.lean)
allows an arbitrary eastern continuation. With a diagnostic
flip at the late copy the step still restores a 46-cell prefix.
The shorter invariant suffices for every subsequent early input.
The unmodified orbit needs no interventions.

For the [Triad](../../penta/triad/README.md) address S + 3j + i, the three
child sites i = 0, 1, 2 always show the same three bits in the
order selected by S modulo 3. This gives simultaneous values
at the requested times. There is no evidence here that an
emission at visit j determines its child. An autonomous
implementation still needs to transfer distinct records from
successive visits.

## Replay

```sh
python3 -m research moving_reel_thread_trio 101 12 --trace
python3 -m research moving_reel_thread_trio 101 12 --edit 4
python3 -m unittest discover -s tests -p test_moving_reel_thread_trio.py
lake build Rule30.MovingReelThreadTrioAffine
```

The [replay](moving_reel_thread_trio.py) takes the desired
logical triple abc and computes pqr. It checks every 53-cell
record on an ordinary run. After a diagnostic flip it checks
the 46-cell core and every subsequent early input. The
[tests](../../../tests/python/moving_reel/test_moving_reel_thread_trio.py) compare all eight
launches, each child phase and selected diagnostic runs.
