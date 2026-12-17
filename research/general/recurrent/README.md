# A gate that feeds itself and writes a second register

Set two independent bits at sites 21 and 24. A physical Rule 30 gate
computes the first bit, G. Another cell 350 sites from the local
storage cell holds H. After 1,293 more ticks the two values appear
eight sites apart. Thirteen ticks later a cell reads **H XOR G**.
This is the stored input of the next write.

The sender keeps running. It issues a result every 52 ticks as the
earlier signals travel. No cells are edited in the ordinary run.
The same moving circuit operates indefinitely.

[Replay the two registers](recurrent_flow.py) ·
[See the register proof](../../../Rule30/RecurrentFar.lean) ·
[Check the signal and write](../../../Rule30/RecurrentDelay.lean) ·
[Follow every round](../../../Rule30/RecurrentFlow.lean)

```sh
python3 -m research recurrent_flow 10
python3 -m research recurrent_flow 10 --edit 0 --gate
python3 -m research recurrent_flow 10 --edit 0 --gate --memory
```

## The first write

For issue k add 52k to each tick below and subtract 24k from each
site. The two raw initial values become G and H for issue zero.
If an issue sees G and H, the next sees NOT G and H XOR G.

| Tick | Site | Value |
| ---: | ---: | --- |
| 3175 | −1393 through −1391 | Inputs of the sending gate |
| 3176 | −1392 | G, the output of that gate |
| 3178 | −1391 | G in local storage |
| 3178 | −1041 | H in the second register |
| 4469 | −1475 | G again |
| 4469 | −1467 | H again |
| 4480 | −1474 | NOT H |
| 4482 | −1473 | H XOR G |

For example, the first run starts with G = 1 and H = 0.
The write at tick 4482 changes the stored bit to 1. At tick 4521
the next receiver already has this 1. Its incoming gate signal is
0, so the write at tick 4534 keeps the 1. At tick 4586 a 1 arrives
as the controlling signal, returning the stored bit to 0.

The [loader](../../../Rule30/RecurrentPair.lean) takes 244 turns of 13 ticks
before the first issue. A 699-site packet and the left half-line
then return to the specified state every 16 turns, 96 sites farther
left. The 16 phases cover all assignments to two local controls,
the local stored bit and the second stored bit. Both controls are
high on every fourth turn, when a signal is issued. The four possible
pairs of stored bits all occur in every four consecutive issues.

## Testing which cells control the result

In a comparison copy, flip the sending gate output at tick 3176.
The gate signal at tick 4469 changes. The old stored bit at that tick
and its complement at tick 4480 stay unchanged. The write at tick
4482 changes for **each** of the four initial pairs.

Independently flip the complemented memory cell at tick 4480.
This also changes the result for every initial pair, including after
the earlier gate flip. Flipping both recovers the original result.
The same two tests work at any chosen issue k on the ordinary orbit.

`Far.Running.controlled` proves these comparisons by checking all
eight incoming contexts at the receiver, followed by both choices
at the memory cell. `Far.Running.link` proves the next receiver reads
the preceding result on the unedited orbit. `Far.every` and `Far.test`
allow any issue number. The comparisons establish dependence on two
specific physical cells. Other cells can also carry information.

A [longer check](../../../Rule30/RecurrentReset.lean) follows a single gate
edit with no memory edit. Exactly 56 issues later the entire legal
packet has returned with G and H both zero. This holds for all four
initial pairs. In particular, if G = 0 and H = 1 then the gate edit
clears the second register. Every subsequent sampled triple of the
sender stays unchanged, even before the entire packet recovers.
The ordinary orbit returns to the original pair after 56 issues.

```sh
python3 -m research recurrent_flow 01 --edit 0 --gate --issues 61
python3 -m research recurrent_flow 01 --edit 0 --output --issues 2
```

The second command illustrates a limit of the result. Changing just
the sampled output at tick 4482 leaves the next receiver's stored bit
unchanged in the four replays. Its equality to the preceding output
is proved on the ordinary orbit. The evidence for a causal write
comes from the earlier gate and memory edits, including recovery of the
full packet after the gate edit.

## The sending gate is a feedback circuit

[Replay the gate](recurrent.py) ·
[Read the shift rule](../../../Rule30/RecurrentRun.lean) ·
[Follow a write](../../../Rule30/RecurrentCapture.lean) ·
[See the control sites](../../../Rule30/RecurrentLoop.lean)

The sender also works by itself, using only the first 102 sites of
the packet and allowing arbitrary cells to its right. This shorter
initialization varies sites 8, 6 and 21 independently.

```sh
python3 -m research recurrent 000
python3 -m research recurrent 000 --edit 0
python3 -m research recurrent 000 --edit 0 --operand
```

For this initialization let t = 523 + 13k and i = −169 − 6k.
Read three adjacent bits A, B, C at sites i through i+2 at tick t.
At tick t+1, site i+1 has the actual Rule 30 result
G = A XOR (B OR C). The next visit reads

```text
(B, NOT C, NOT G)
```

Every three-bit string occurs once every eight visits. A gate output
becomes the complement of the next C, then the next B, then the next
A. This last A is the left input of the very same gate three visits
later.

Two additional raw controls a and b are at sites i−10 and i−4.
The stored bit d is C if b = 0 and NOT A if b = 1. A single cell at
site i+2 also presents d at tick t+3. In this description the gate
returns a if d = 1 and NOT b if d = 0. The storage update is

```text
(a, b, d) → (NOT a, b XOR a, d XOR (a AND b))
```

With the shorter loader, a and b initially equal the first two
raw inputs and d is the complement of the third.

At either visit where a = b = 0, flip just G in a diagnostic copy.
Alternatively flip C one tick before G. Either edit has these effects.

* From the next visit onward the sampled triple follows the opposite
  phase, four visits away in the eight-state cycle.
* The two control sites keep their values on every subsequent visit.
  The stored bit read from the triple is complemented on every visit.
* At the third visit after the edit only A changes among the three
  inputs. The other two inputs are both 1. The gate result changes.
* Within 20 visits the entire 102-site packet has the new phase.
  Its left control tape is intact.

The examples with `000` meet the required condition at
visit zero. The intervention tests on the shorter packet are distinct
from the two-register comparison above.

## Construction and limits

Both layouts use the same [left tape](../../../Rule30/RecurrentGround.lean).
Its period is 12,238, followed by a fixed 272-site patch. The right
tail is blank for both loaders. Every 13 ticks six sites farther left,
the negative half-line in the moving frame recurs and supplies the same
19-bit command. The finite checks use exact prefix bounds, including
the [three-tick exterior bound](../../../Rule30/Stride.lean). The replays use
ordinary one-tick updates on a complete finite light cone.

This is a finite moving circuit. Its legal behavior is periodic.
The delay gives many simultaneous signals, but their values follow
a fixed cycle. No unbounded collection of independently writable
addresses or fixed-site halt detector has been constructed.
