# Repeated generations with two input cells and a moving stop signal

For every depth n, a common pair of finite masks detects the **first
empty command** of two terminating runs. Both productive controls
stay silent forever. Each mask is applied on every ordinary Rule 30
tick, including tick zero. The two terminating dates differ. There
are also mask pairs for the two preceding generated reads.

All four runs use the [Square](../square/README.md) program
`(10, 0)`, unit stride, the same layout and the same backgrounds.
Only sites **2 and 3** vary. There is no rewind or startup delay.
The limitation is that the **masks grow with n**. Timing references
are compiled from the known candidate terminal states. This does
not supply a fixed local detector for arbitrary computations.

## The repeated operation

At depth zero the initial queue is `0x0y0010`. Eight commands
generate a word consisting of x+y zeros followed by `10`. Two
commands later the tape is `00` if x and y differ, and `10` if they
agree. The former empties after two more commands. The latter
regenerates `10` through `010` indefinitely.

To add one full generation, take words made of tokens `0` and `10`.
Replace each `0` by `0100` and each `10` by `10`. Processing the
replacement produces the original token and returns to phase zero.
Use this substitution independently on the two variable blocks,
initially `x0` and `y0`. After each expansion pad the shorter version
of each block with trailing zeros to match the longer one. The
padding is even, so it changes neither the output nor the next
phase. The initial and penultimate fixed zeros use the unpadded
substitution, and the final `10` stays fixed.

| Depth | Initial length | Command K comparing 00 and 10 | Empty if x differs from y |
| ---: | ---: | ---: | ---: |
| 0 | 8 | 10 | 12 |
| 1 | 26 | 36 | 38 |
| 2 | 74 | 110 | 112 |
| 3 | 182 | 292 | 294 |

Every added pass consumes its entire input and freshly writes the
whole next word. All four versions have the same length at every
level. The command count K is 10 plus the sum of the added lengths.

## Physical layout and guards

For input length m, lay phase-zero Canal through site −m. Place
zeros through site 1, x at site 2 and y at site 3. The fixed `100`
header begins at site 4 and the rest of the east is blank.

Moving site i means physical site i+t at tick t. Sites 2 and 3
toggle every tick, so their inequality persists. When unequal,
site 1 toggles too. Its XOR with site 3 then always equals y.
Those three sites disable both masks on the productive branches
and select the correct candidate on the successful branches.
This guard already reflects the two input bits. It does not
compute a previously unknown decision.

For each stage use the two positive templates, one per y. For
the corresponding starting word w, command k and target tape v,
form the moving reference at `age(k,v) − age(0,w)` and take the
contiguous interval from the listed tap through site 4.

| Tape | Command | Western tap | First tick at depth 0 for x,y = 0,1 | First tick for 1,0 |
| --- | ---: | ---: | ---: | ---: |
| 00 | K | K+3 | 10,605 | 10,617 |
| 0 | K+1 | K+3 | 13,677 | 13,689 |
| Empty | K+2 | K+4 | 19,821 | 19,833 |

The [reach theorem](../reach/README.md) makes these first reports
exact. At any smaller western reach an earlier movie is identical,
including the whole future of the more eastern sites. Masks can recur
after a successful first match. The tests themselves compare finite
words with no phase argument, and never advance the source.

## One-cell diagnostic

On a copy at either generated read, flip just the actual moving
head tap at rank k+1. This excludes every parse beginning with the
old zero and spoils this and all later scheduled matches. A further
criterion guarantees permanent suppression. Compare that edited
row with the original row a half-turn later, after 2ᵏ⁺¹ more ticks.
If the two still differ strictly east of tap k+2, the edited ray
can never meet a matching original ray again.

At depth zero both singleton edits satisfy this test. Their head is
at moving site −22. The additional discrepancy is at −26, with the
next tap at −27. All three signals are then absent forever after
the diagnostic change. Permanent veto at arbitrary depth requires
the extra discrepancy or a separate argument. None of the normal
runs uses an edit.

## Checks

[Substitution](../../../Rule30/QueueDialBraid.lean) · [Source](../../../Rule30/QueueDialBraidSource.lean) · [Board](../../../Rule30/QueueDialBraidBoard.lean) · [Guard](../../../Rule30/QueueDialBraidGuard.lean) · [Masks](../../../Rule30/QueueDialBraidMask.lean) · [Edit](../../../Rule30/QueueDialBraidEdit.lean) · [Permanent veto](../../../Rule30/QueueDialBraidSeal.lean) · [Depth zero](../../../Rule30/QueueDialBraidZero.lean) · [Result](../../../Rule30/QueueDialBraidResult.lean)

```sh
lake build Rule30.QueueDialBraidResult
python3 -m unittest discover -s tests -p test_queue_dial_braid.py
python3 -m research queue_dial_braid --full
```

Full mode compares the entire moving strip with ordinary samples
for the four depth-zero runs and both edited copies. The finite
replay supplements the Lean proofs for arbitrary depth and time.
