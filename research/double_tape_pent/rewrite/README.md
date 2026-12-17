# A returning phase rewrites a distant command

The [five-state station](../overview/README.md) can rewrite an actual
bit of its next command. A preloaded digit travels east. The last
returned control bit travels west. They meet across a blank interval
of arbitrary length. At that moment Rule 30 writes their XOR into the
high bit of a 19-cell command, with the entire lower continuation
preserved. The command launches a new packet, an optional five-state
device processes it, and the result returns to the original station.

Import `Rule30.DoubleTapePentRewriteChain`. Names below are relative
to `Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Rewrite`.

## Motion and update

At the beginning of a pass, q is the control on site −2 with a high
guard on −1. For a returning five-state phase, q is low precisely in
state zero. The preloaded data d is at site −4 − 2k. The compiler
takes d, distance k, a payload and the desired lower continuation.
It does not need q.

| Relative tick | Sites | Observation |
|---:|---|---|
| t from 0 to k | −4 − 2k + t and −2 − t | d and q with all intervening sites low |
| k + 1 | −3 − k | New command bit w = d XOR q |
| k + 1 | −21 − k through −3 − k | Packed command 123171 + 262144w |
| k + 66 | −32 − k through −25 − k | Packet 2 for low, packet 3 for high |
| k + 66 + 13D | Eight sites starting at −32 − k − 6D | Answer of a D-command payload |
| 3209 + 11k + 73D | Station at −2 | Next phase, with a fresh lower continuation |

`converge` proves all the approach readings and `written` gives the
single update. `Pass.natural` verifies the complete command, packet,
answer and return. The next four command words after the rewritten
one are 295808, 140453, 140453 and 140453.

## Testing the causal path

`Pass.accept` allows either value on the rewritten bit. Apart from
the new value and all cells farther west, only a single high guard
immediately east of it is needed. Every other eastern cell can be
replaced, including any surviving copy of q. The selected packet
still depends on the newly written bit. `Pass.one` and
`Pass.switched` give the intervention on just that bit, preserving
the same unread lower tape.

An empty payload returns phase 0 or 1 according to w. A programmable
`choose` pass assigns any destination phase to each value in
3939 + 11k ticks. `execute` covers all passes of an arbitrary stream,
and `periodic` supplies ultimately periodic exteriors when the
sequence of passes is ultimately periodic.

`forwards.command` shows that one intervention in a sequence of
reversible bit transfers flips every later rewritten command. In
`reaching`, pass j uses distance j, so those later writes occur
arbitrarily far west on a single orbit. This example uses a growing
preloaded sequence of blank intervals. Each data slot is consumed
once. Reusing an unbounded collection of previously written digits
remains open.

## Physical replay

```python
from research.double_tape_pent.rewrite.double_tape_pent_rewrite import Pass, replay

program = [Pass(17, 1), Pass(101, 1), Pass(200, 0)]
assert [a.returned for a in replay(program, 0)] == [1, 0, 0]
assert [a.returned for a in replay(program, 0, edits={0})] == [0, 1, 1]
```

The replay records each written bit just before the optional flip.
All packet and return readings come from the subsequent physical
trajectory. Raw payloads should come from certified devices.

```sh
lake build Rule30.DoubleTapePentRewriteChain
make preload_fast orbit_fast
python3 -m unittest discover -s tests -p test_double_tape_pent_rewrite.py -v
```
