# Correcting repeated write errors in a running Rule 30 machine

[Invert with a faulty write](https://rule30.computer/#circuits?demo=growth&mode=vote&t=136514) · [Break the code](https://rule30.computer/#circuits?demo=growth&mode=vote&word=1%2FHHH%2F110&t=206051) · [Nine instructions](https://rule30.computer/#circuits?demo=growth&mode=vote&word=1%2FXHHX01XHH%2F100100100&t=625833)

**A bit can change on every instruction and still survive a bad write
in every three consecutive writes.** The output is one physical cell.
A controller can hold the bit, invert it, set it to one or clear it.
The same controller works for either starting bit. Errors can recur
forever. The positions of the errors need never be supplied to the
controller.

This protects one logical bit in the [three-slot Toggle circuit](../holly_toggle/README.md).
The [Canal repetition transmitter](../../watch_head_canal/repetition/README.md)
instead tolerates a single damaged copy at initialization.

## What to watch

An instruction takes 69,537 Rule 30 ticks. Times below count from
the start of the instruction.

| Tick | Physical sites | What happens |
| ---: | --- | --- |
| 0 | 4, 6, 7 | The three latest stored values are present. Invert the reading at 4. |
| 66,977 | 1,188 | Read the correct result directly, high for 1. |
| 66,987 | 1,184 | A second copy appears. This is the write that may be corrupted. |
| 69,537 | 4, 6, 7 | The two newer slots and the actual write have returned in order. |

The observation at 1,188 is an ordinary bit of the space-time diagram.
The observer samples it once per instruction, with a fixed offset.
It requires no comparison, majority calculation or copy of the program.
This is a clocked output. Identifying arbitrary cyclic-tag halts by
a fixed local event remains open.

## Why majority works while the bit is changing

Start with three copies. Take the three stored readings from oldest
to newest. Advance each to the current instruction using just the
operations that occurred since that reading. Vote on those three
predictions. Keep the newest two readings and append the result.

For example, begin with 111. Invert the bit, but flip the write back
to 1. The next instruction is hold. All three physical slots contain 1.
A majority of the raw slots would be wrong. Two of the readings predate
the inversion, so their predictions are both 0. The third predicts 1.
The machine generates 0 and the slots become 110.

For operations f, g, h in order, the gate implements

```
(a, b, c) ↦ majority(h(g(f(a))), h(g(b)), h(c)).
```

Two holds pad the beginning. The compiler makes an eight-entry truth
table from this short instruction history. It never uses the data bit
or the expected answer. Each clean stored value makes a correct
prediction, including across a set or clear. Every three consecutive
slots contain at least two clean ones. The result follows by induction
even if the next write is itself damaged.

## Try a sequence of errors

```sh
make orbit_fast preload_fast
python -m research hidden_tile_holly_vote 1 XHHX01XHH --right 110010010101 --flip 0 3 6
python -m research hidden_tile_holly_vote 1 HHH --flip 0 1
VOTE_FULL=1 python -m unittest discover -s tests -p test_hidden_tile_holly_vote.py
lake build Rule30.HiddenTileHollyVoteLimit
```

The nine instructions produce **000101000** despite flips on writes
0, 3 and 6. The AVX-512 replay evolves one 625,833-tick cone,
sampling both sites and every returned packet. It includes the
disturbances after sampling the designated writes. The second example
breaks the spacing requirement and produces **110** instead of **111**.
The third hold is already wrong.

## What can be disturbed

* The example permits one flip in **any sliding window** of three
  writes. A flip on the last write of one group and the first of the
  next group would violate the condition. The three initial abstract
  copies can also participate in this limit if encoded as a valid
  packet. Changing an arbitrary physical cell of the initial packet
  can damage its framing.
* At the start of **every** turn, everything from site 11 eastward
  can be assigned arbitrarily, even in a run with bad writes. No other
  protection against changes to the program or internal cells is assumed.
* Without injected faults, the trajectory is unmodified Rule 30.
  An ultimately periodic instruction stream has fixed periodic
  exteriors shared by both inputs. Arbitrary infinite instruction
  streams need not give periodic backgrounds.

## Lean proof

[Tap](../../../Rule30/HiddenTileHollyVoteTap.lean) proves the early read
from the actual Rule 30 neighborhood. [Code](../../../Rule30/HiddenTileHollyVoteCode.lean)
and [Run](../../../Rule30/HiddenTileHollyVoteRun.lean) connect the prediction
to all three physical slots and the interrupted evolution.
[Machine.fixed](../../../Rule30/HiddenTileHollyVoteMachine.lean) gives the
common encoding and ordinary orbit. [Disturbed.read](../../../Rule30/HiddenTileHollyVoteExterior.lean)
allows a new eastern exterior each turn. [twoBad](../../../Rule30/HiddenTileHollyVoteLimit.lean)
certifies the consecutive-error counterexample.
