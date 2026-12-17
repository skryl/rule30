# One column announces and returns the answer

An arbitrary finite [Reef program](../solo_fence_reef/README.md)
now reports both outcomes on one stationary column. Read site 0 from
tick 0. Let t be the start of its first `00`. The answer is the raw
bit at site 0 at tick **t+12**. Both branches produce the first pair
at exactly the same time. The listener needs no program, size, bound
or phase.

The input consists of three arbitrary adjacent bits a,b,c. The first
physical operation selects a when b is high and c otherwise, producing
ternary state 1 for high and 2 for low. Each requested map then applies
to the current ternary state. The returned bit tells whether the final
state equals 1. A map such as `120` sends 0 to 1, 1 to 2, and 2 to 0.
All 27 maps cost three instructions each.

## One common exterior

For k maps define `r = 1 + floor((3k+3)/5)`. The background is
`010110100111100` in increasing site order from 0, repeated in both
directions. The finite installation changes only sites `30r+2`
through `255r+4`. Its final three sites are the raw operands. Their
values can change independently, with no change to any instructions.
The same result holds for an arbitrary infinite eastern continuation
beyond the operands.

The input multiplexer and compiled maps are followed by one to five
select instructions. These normalize state 1 to `001` and all other
states to `011`. Two new terminal instructions, `0x006` then `0x09f`,
complete the `5r` instructions at tick `30r`. Their eight-site output
starts at site `240r+2`. It belongs to one of the following sets, with
the lowest bit at the western site.

| Result | Terminal words |
|---|---|
| 1 | `0x24`, `0x84` |
| 0 | `0x44`, `0xc4`, `0xe4` |

Every terminal word launches the same leading `001` pattern at
`240r` five ticks later. A six-tick step advances this front three
sites west. After three steps the ten sites starting at the front
fall into two classes. Each step exchanges them for every possible
eastern suffix.

| Bit at relative site 6 | Ten-site words |
|---|---|
| 1 | `0x0e4`, `0x2e4`, `0x3e4` |
| 0 | `0x224`, `0x324` |

The class at step j gives the result XOR the parity of j. At step
`80r` the front reaches the origin. Site 0 shows its first `00`
starting at `510r+5`. At this instant site 6 holds the answer. Two
more steps preserve the class and move relative site 6 onto site 0.
This gives the same answer on the original column. These formulas
prove correctness and are never passed to the listener.

## A finite observer

The listener has fifteen states. Two pending states remember whether
the preceding sample was low. Eleven delay states skip ten samples
after the first adjacent lows and then record the following bit. Two
terminal states retain that answer forever. In particular, later pairs
of lows cannot change the result. Lean proves both existence and
uniqueness of the committed answer, including after every cutoff.

This is a first-trigger observer with finite memory. It does not
claim that the raw column remains constant after the answer or that
every later `00` introduces another answer. The ternary program
still contains a finite, precompiled sequence of maps.

## Replay

```sh
python3 -m research double_relay_bobbin_track_solo_fence_reef_reply 100 120 201
python3 -m research double_relay_bobbin_track_solo_fence_reef_reply 101 120 201
python3 -m research double_relay_bobbin_track_solo_fence_reef_reply 100 120 201 --flip
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_solo_fence_reef_reply.py'
```

The first two rows differ only at site 514. Both announce at tick
1025 and return different bits at 1037. Their terminal words are
`0x44` and `0x24`. The third run is a diagnostic copy of the first.
At tick 48 it flips the live ternary selector at site 489 before the
two terminal commands. This changes the terminal word to `0x84`.
All earlier readings of site 0 up to tick 1036 match the first
example, and tick 1037 changes to high. No interventions occur in
the two ordinary replays.

## Proofs

Import `Rule30.DoubleRelayBobbinTrackSoloFenceReefSwitch` in namespace
`Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef.Reply`.

* [Cases](../../../Rule30/DoubleRelayBobbinTrackSoloFenceReefCases.lean) and
  [Answer](../../../Rule30/DoubleRelayBobbinTrackSoloFenceReefAnswer.lean)
  certify arbitrary upper continuations and the two classes.
  See `stable`, `Path.sameSite` and `Header.answer`.
* [Issue](../../../Rule30/DoubleRelayBobbinTrackSoloFenceReefIssue.lean) and
  [Install](../../../Rule30/DoubleRelayBobbinTrackSoloFenceReefInstall.lean)
  prove `couple`, `Equipped.common`, `Equipped.first` and
  `Equipped.read`.
* [Listen](../../../Rule30/DoubleRelayBobbinTrackSoloFenceReefListen.lean)
  and [Literal](../../../Rule30/DoubleRelayBobbinTrackSoloFenceReefLiteral.lean)
  give `Equipped.listen`, `arbitrary`, `finite`, `fixed`, `correct`
  and `cofinal`.
* [Switch](../../../Rule30/DoubleRelayBobbinTrackSoloFenceReefSwitch.lean)
  proves `Equipped.change` and `Equipped.intervene` for the generated
  selector. The single changed cell determines the answer while
  preserving the same first trigger in both trials.
