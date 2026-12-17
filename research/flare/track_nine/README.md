# Nine gives a fixed detector arbitrarily many possible alarm times

For each number `J` of timing switches, one finite installation on a
period-143 Rule 30 background supports **J+1 different times** for the
first missing heartbeat at site 2, plus a permanently intact clock.
Each switch copies one bit of the cyclic tag input, possibly inverted.
The positions of all the switches are fixed across these alternatives.
Setting up the row requires no simulation of either machine.

This is a restricted eight-rule family with a simple input format.
The timing switches encode a delay in unary and the veto bit decides
the outcome. The three raw command contacts are three views of the
same wave. This leaves open how a moving, general-purpose queue could
send a signal at an unknown execution time.

## Try it

```sh
python -m research flare_track_nine 0 0
python -m research flare_track_nine 0 1
python -m research flare_track_nine 1 0
python -m unittest discover -s tests -p 'test_flare_track_nine.py'
```

| Veto bit | Timing bit | First empty command | First 00 ends at site 2 |
| --- | --- | ---: | ---: |
| 0 | 0 | 4,456 | 14,317 |
| 0 | 1 | 4,520 | 14,603 |
| 1 | either | never | never |

A larger run with 113 timing bits offers 114 possible alarm times.

```sh
python -m research flare_track_nine 0 "$(python -c "print('1'*56+'0'*57)")" --extent 455
```

The AVX-512 replay through tick 911,499 checked all 3,130 requests
through the first alarm. Command 273,256 was the first empty one.
The first 00 at site 2 ended at tick 895,197. The replay evaluates the
tag source and the literal Rule 30 cone independently. Finite tests cover
only the displayed prefixes. Lean proves the infinite claims.

## From the input to the dates

Use the [Track](../../double_relay_bobbin_track/three/README.md) table with payload
`111111111`. Choose U at least 5 with `4J ≤ U` and `9U+1` a power of
two. Start at U = 7 and replace U by `64U+7` as needed. Put
`m=U-J`. Let e be J timing bits consisting of k ones followed by
J−k zeros. Choose the veto bit b. The X input word w has length
`n=4U+5`. At the even indices, starting from zero, put

```text
0 b   e[0] 1   e[1] 1   ...   e[J-1] 1   1^(2m+1)
```

Every odd-indexed bit is free. The first sweep keeps the even indices.
In the second sweep the e bits affect execution time but are dropped.
Each passing one contributes nine ones. When b is zero this leaves a
leading zero followed by `9U` ones. Repeated halving of that power-of-two
length reaches a single zero and then emptiness. When b is one we get
`9(U+1)` ones. Exact halving preserves a factor of three, and the next
expansion restores a factor of nine. The tape stays nonempty.

The [sparse schedule](../../double_relay_bobbin_track/stride/README.md) requests raw heads
at command indices `40n−30+64i` and 10 and 20 commands later.
For `d=6U+m+1`, all three heads are low at every request except
`i=d+k` with b zero. There they are all high. The first empty command
then has index `40n+64(d+k)`. This statement concerns only requests on
the schedule. Other high commands occur off the schedule.

## What physically runs

The unmodified row at z is Flare's `bit(38+z)` throughout both tails.
At x = 271 copy b from w[2]. At `153+143(d+i)`, for i below J, install
the complement of w[4+4i]. At i = J install a one. Those are all the
edits. When the veto bit is one a protected station blocks all later
disturbances. Otherwise the first nonzero timing slot or the final
sentinel sends a wave west.

For request i, read sites 131, 130 and 129 at ticks `46+286i`,
`47+286i` and `48+286i`. These are literal cells on one evolving row.
They equal the three requested command bits through the alarm, and
forever on a live run. A user watching site 2 needs only the first two
consecutive zeros. The pair completes at `303+286(d+k)` on a firing
run. The external command schedule serves to compare traces and is
unneeded by the stationary detector.

## Lean entry points

* [Raw heads](../../../Rule30/DoubleRelayBobbinTrackNineSignal.lean) proves the
  command dates and source exhaustion. These results also hold with e
  in arbitrary order and k the number of ones.
* [Physical plate](../../../Rule30/FlareTrackNinePlate.lean) and
  [contact traces](../../../Rule30/FlareTrackNineSignal.lean) prove the wave,
  shield, contacts and first missing high. The physical date uses the
  first zero in e or the sentinel, hence the unary layout.
* [Link](../../../Rule30/DoubleRelayBobbinTrackNineLink.lean) proves agreement
  at every request until the local alarm and equivalence to source
  exhaustion.
* [Family](../../../Rule30/DoubleRelayBobbinTrackNineFamily.lean) proves the
  single-bit wiring and the unbounded number of possible dates at
  common widths.
