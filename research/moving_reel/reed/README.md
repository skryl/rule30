# A physical selector for one two-counter instruction

The selected word in [Needle](../needle/README.md) came from
reading even frames. Here a Rule 30 gate suppresses the intervening
frames at a second site. The same physical output carries a local
alarm exactly when the successor label is stopped.

## The two pins

Install one 66-tick slot per pair of bits. All slots have the same
driving trace on site 5 except for the data bit at tick 32 and the
veto at tick 36. At tick 41, site 6 holds the data bit AND the
negation of the veto.

| Data | Veto | Output |
| --- | --- | --- |
| 0 | 0 | 0 |
| 0 | 1 | 0 |
| 1 | 0 | 1 |
| 1 | 1 | 0 |

The initial western patch is computed backwards from these short
traces. The eastern interface can be any member of the allowed
nine-cell set. Every slot restores that interface and the entire
specified western continuation. These are claims about separate
initial conditions. No site is overwritten as the automaton runs.

At site −9 the 15-bit word `0x5554` (low bit first) appears exactly
once per slot at tick 41. With a high output the 16-bit word there
is `0xd554`. Two such highs 66 ticks apart are an alarm. A monitor
can keep the first observation until the second arrives, or use a
single fixed window from −75 through 72 at the start. The detector
uses the same condition at every tick for every program. The
terminal phase forbids the marker forever.

## Which instruction is installed

With a table of `m` instructions the source word has `2^x` X tokens,
`2^y` Y tokens and one final label. The **installer reads that last
label and indexes the table**. It archives the original word in
vetoed frames on site 5, then expands each symbol using this table.

| Instruction | X copies | Y copies | First exit | Second exit |
| --- | ---: | ---: | --- | --- |
| Increment X | 4 | 2 | next | next |
| Increment Y | 2 | 4 | next | next |
| Test and decrement X | 1 | 2 | nonzero | zero |
| Test and decrement Y | 2 | 1 | nonzero | zero |
| Already stopped | 2 | 2 | current | current |

The installer looks up the halt flag of each candidate label and
includes both. Each frame has two copies of the flag, one zero,
then a presence bit and a binary symbol number with a zero after
each bit. The alternating veto is low throughout every even frame
and high throughout every odd one. It is part of the initial patch.
No register test or choice of exit is an input to the installer.

One tested token leaves the first exit vetoed. Any larger power of
two leaves the second exit vetoed. A frame erased on site 6 has
no presence bit, no data and no flags. Reading every present letter
there yields the next canonical counter word. Only a selected halt
label can produce adjacent marked highs. An already stopped input
reproduces its word and also signals.

For example, take a two-instruction program whose first instruction
decrements X and loops on nonzero, jumping to halt on zero. With
both registers initially zero, the 13 raw frames give an alarm
starting at tick 8,753. With X initially one the very same candidate
labels are emitted on site 5 and there is no alarm at any time.

## What remains

This is **one transition**. The table index, expansion and alternating
veto schedule are prepared anew for a further transition. The
challenge is to feed the actual surviving label and tokens into
another expansion on the same orbit.

With `N` source letters the installation uses at most `6N+2` frames.
A frame has `2*(floor(log2(m+2))+2)+3` slots. With `L` slots the
initial row agrees with one fixed period-143 background outside
`[−17−2112L,16]`. The frame bound suffices to read the word. Alarm
correctness has no time bound.

## Verification

[Reed.gate](../../../Rule30/MovingReelReedColumn.lean) proves the two inputs
and the physical selector. [Reed.allTimes](../../../Rule30/MovingReelReedTrain.lean)
and [Reed.exactTimes](../../../Rule30/MovingReelReedAlarm.lean) characterize
the marked highs and the alarms. [Reed.agreement](../../../Rule30/MovingReelReedRun.lean)
proves the output word and halt criterion for arbitrary programs
and configurations. The same file proves input injectivity, fixed
exteriors and locality. Native replay independently samples all
ticks through the slots and one extra interval. Only the proofs
rule out all later false alarms.

```sh
lake build Rule30.MovingReelReedRun
python3 -m research moving_reel_reed --full
python3 -m unittest discover -s tests -p test_moving_reel_reed.py
```
