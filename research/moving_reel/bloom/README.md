# A physical variable-length Track substitution

Read **site −127 every eleven ticks**. A cold launch generates
`1011001110000`. An empty gap emits `0`. These two operations
concatenate for arbitrary finite input. No further commands are
supplied for the last twelve bits of a launch.

This gives an exact [Track](../../double_relay_bobbin_track/overview/README.md) substitution
for one particular thirteen-bit program. It also gives a prefix code
for the operations of any other Track program. Delivery of the emitted
word to a fresh writable register remains open.

## How one pulse writes thirteen bits

The [single-pulse calculation](../../../Rule30/MovingReelBloom.lean) reconstructs
the lower temporal columns of an ordinary [cold write](../gauge/README.md).
It proves every bit of the thirteen samples in Lean. The [encoder](moving_reel_bloom.py)
uses the cold write and the background, with no copy of the output
pattern in its instructions.

| Input | Physical duration | Site −127 sampled every 11 ticks |
|---|---:|---|
| 0 | 11 ticks | `0` |
| 1 | 143 ticks | `1011001110000` |

Input spacing therefore depends on the symbol. The output clock is
uniform. At each return the [remaining western field](../../../Rule30/MovingReelBloomLane.lean)
is intact. No subsequent input can change a sample of this symbol.
The first output bit recovers the input and determines the length.
[Injectivity](../../../Rule30/MovingReelBloomRun.lean) follows for whole words.

## Selecting a register and testing its output

Start with any false-half Track register u of length n. As in
[Recast](../recast/README.md), form one independent block per binary
digit of n, least significant first. A zero digit contributes an
eleven-tick gap. At a set digit i, copy the input at stride 2^(i+1)
starting at zero into two lanes, odd positions first, even positions
second. Insert one fixed test between the two lanes. No program size,
beacon offset, winning rank or desired alarm date enters this layout.

* Each even halving leaves exactly the canonical row of the next
  register after eleven ticks. The [layout bound](../../../Rule30/MovingReelBloomDeck.lean)
  is n + 3D slots for D length digits, on the common 143-periodic
  exterior.
* Let h be the first set digit and v the first true-half register.
  At tick 11h the first selected lane starts. Site −127 then emits
  the [complete next Track register](../../../Rule30/MovingReelBloomTrack.lean)
  for the thirteen-bit program, one bit per eleven ticks.
* Let L be that output length. Any high has set a physical marker
  at site 9 by tick 11(h+L). It blocks the following test. All later
  tests remain quiet and the [even lane](../../../Rule30/MovingReelBloomBank.lean)
  follows at 11(h+L)+143. Together the two output strings determine
  all of v.
* If the odd lane was all zeros, sites −2 through 1 first read
  `0011` at **11(h+L)+163**. All ticks are covered from zero.
  A separate diagnostic flips site 9 on test arrival, 31 ticks before
  the report. That intervention suppresses the alarm forever and
  restores the even lane. The normal execution uses no intervention.

## Scope of the compiler result

For another payload P, each thirteen-bit token stands for one emission
of P. The physical signal only gives P literally when P is the pattern
above. [Bloom.fixed](../../../Rule30/MovingReelBloomCompiler.lean) proves the
fixed two-counter compilation halts exactly when **some** supplied
false-half register reports. Every such register of a nonhalting
program remains quiet forever. These are separate initial rows.
Generating and installing the next controller word on one orbit is
the remaining step for this approach.

## Replay

```sh
lake build Rule30.MovingReelBloomCompiler
python3 -m research moving_reel_bloom 10000000100000001000 --full
python3 -m research moving_reel_bloom 10000000000000001000 --full
python3 -m unittest discover -s tests -p test_moving_reel_bloom.py
```

The first example reaches v = `111`, emits one thirteen-bit pattern
and later emits two more for the even lane. The second reaches
v = `101`, emits a zero and first reports at tick 196. Native replays
sample finite traces. The Lean proof supplies the unbounded quiet case.
