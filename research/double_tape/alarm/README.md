# A stationary alarm for an arbitrary guarded signal

[The Lean theorem](../../../Rule30/DoubleTapeCascadeMount.lean) turns a raw
signal into a fixed Rule 30 detector. The physical sites are 192
through 208. The required word in increasing site order is
`01001000110010001`. The theorem covers every tick for all time.

Take any row x, ray j and natural n. The only hypothesis is that the
guard at physical site j+8n+1 is one at tick 8n. Write q for its
left neighbor at the same tick. In the namespace
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade.Alarm`,
`mount.eventually` proves the equivalence

```lean
detector.eventually (mount x j n) ↔ frame x (8*n) j=true
```

The reporting time is T−8 with
`T = 808 * (((14*n+1) / 101) + 1)` using integer division. Hence
112n+16 ≤ T ≤ 112n+816. When q is one the first hit is exactly at
the reporting time. When q is zero no hit ever occurs.

## What the construction preserves

The old ray j moves to `src n = 200+T−16n`. Every initial cell at
or above j is preserved up to this translation, as is every later
value on those rays. The new lower material depends only on the
16n cells from j through j+16n−1. In particular, edits at j+16n or
higher leave the full lower preparation unchanged. Below 200−11T−240
the row is ordinary period-101 stock. The upper input may be arbitrary,
including a finite patch and a fixed periodic tail.

[The terminal example](../../../Rule30/DoubleTapeCascadeTerminal.lean) takes
an arbitrary natural b on the [base-four cascade](../infinite/README.md).
Its command q is a single cell at site 200+T. Changing q modifies
no other initial cell. The detector eventually fires exactly when
the command is one and b is zero.

## How silence is certified

* [The delay line](../../../Rule30/DoubleTapeCascadeDock.lean) propagates the
  raw flag through extra zero digits. Each eight-tick stage preserves
  both the flag and its true guard. The [synchronization proof](../../../Rule30/DoubleTapeCascadeFast.lean)
  follows forced predecessors through three initial blocks and then
  a 37-block cycle, covering exactly one 4064-site spatial period.
  This bounds the part of the line affected during preparation.
* [The packed exclusion](../../../Rule30/DoubleTapeCascadeAlarmCode.lean)
  rules out the 16-cell prefix on the earlier profile. It checks
  every spatial offset and all eight phases. At the intended alignment
  the seventeenth cell is the arriving raw flag.
* [The stock preimage](../../../Rule30/DoubleTapeCascadeRewind.lean) places
  ordinary stock below physical site 200 at T. Each inverse tick
  terminates at a synchronizing 010. A zero flag then installs a
  [right-moving marker](../../../Rule30/DoubleTapeCascadeAlarm.lean) at 200.
  Its protected region expands forever. A finite check covers the
  ticks immediately after the sample and the first 100 ticks of the
  marker. Thereafter the first seven alarm cells already disagree
  somewhere with every stock phase.

This is a reporter for a signal at one chosen checkpoint. A machine
that runs for an unknown number of operations still needs a reusable
way to present its first halting signal.

## Replay

```sh
lake build Rule30.DoubleTapeCascadeTerminal
python3 -B -m unittest discover -s tests -p 'test_double_tape_alarm.py'
python3 -m research double_tape_alarm 0
python3 -m research double_tape_alarm 0 --hold --extra 2020
python3 -m research double_tape_alarm 1024 --extra 2020
```

The [Python implementation](double_tape_alarm.py) constructs the
entire finite patch, both periodic tails and the translated source.
The tests run actual orbits including arbitrary guarded inputs,
single-cell command edits and a full inverse synchronization cycle.
The all-time exclusion is proved in Lean.
