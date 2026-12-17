# A computed bit chooses where to write

Start with two bits U and V in the six cells `U111V1`. A gate
sends NOT V to the receiver two rays away. The receiver reads the
message, combines it with U, then writes a new six-cell register.
Its two data cells have both been preloaded with ones. The result
decides which of the next two destinations can change. All of this
repeats indefinitely in a single Rule 30 orbit.

```sh
python3 -m research target_switch 11
python3 -m research target_switch 11 --flips 0001
```

The first run uses no intervention. The second changes just one
physical output at tick 28. This switches the address of the next
write. At tick 56, sites −28 and −24 show `10` in the first run and
`01` in the second.

## Every 28 ticks

Use coordinates y = physical site − tick. The source and receiver
start on rays 4 and 0, and the next pair occupies rays −42 and −38.
One round has the following observations in ordinary physical sites.

| Tick | Site | Value |
| --- | --- | --- |
| 0 | 0 and 4 | U and V |
| 1 | 5 | NOT V |
| 2 | 4 | NOT V |
| 3 | 3 | U XOR V |
| 5 | −37 and −33 | 1 and 1 |
| 28 | −14 and −10 | NOT (U AND V) and U OR (NOT V) |
| 31 | −11 | V |

When V is 1, exactly one destination falls to 0. U selects the
left cell when it is 1 and the right cell when it is 0. At tick 31
the new receiver reads the two outputs and recovers V. The next
round uses both outputs in exactly the same way. Its observations
are shifted 28 ticks later and 14 sites left.

For U = 1, the first round writes `(NOT V, 1)`. At tick 33 both
following destinations are 1. Tick 56 leaves them at `(V, NOT V)`.
The same values recur 42 sites farther left every 84 ticks.
With both input bits 1, the sequence of pairs is

    11    01    10    11    01    10    11    ...

Each step writes on new rays. The first step clears the left
destination, the second clears the right and the third preserves
both. No additional initialization is needed as the number of
visited addresses grows.

## Checking the physical link

In a diagnostic copy, flip any one of the first three intermediate
cells at ticks 1, 2 or 3. The result is the same as reversing V for
the write at tick 28. Only the selected data cell changes. With
U = 1, this puts the zero on the opposite side at tick 56.
Directly changing the low result at tick 28 has the same effect
on the next write. The replay takes the flip flags in time order,
optionally omitting the fourth.

In every case the 42-cell instruction `0x20f1296117c`, packed
lowest site first, and the entire unread program return at tick 28.
A fixed periodic left tail and a blank right tail suffice. The
display generates as many cells as needed by inverting the exact
28-tick return, one bit at a time.

The pair carries three recurrent states. Each destination starts
at `11` and the controller moves on after the write. It does not
yet choose a previously visited address to rewrite.

| Lean file | Result |
| --- | --- |
| [Switch](../../../Rule30/Crossing/Switch.lean) | Sender, receiver and selected destination |
| [Restore](../../../Rule30/Crossing/Restore.lean) | Return of the full interface after every diagnostic |
| [Tape](../../../Rule30/Crossing/Tape.lean) | Fixed left program for a protected instruction |
| [Passage](../../../Rule30/Crossing/Passage.lean) | Common tails and the indefinitely repeating orbit |
| [Targets](../../../Rule30/Crossing/Targets.lean) | Physical sites, target selection and downstream effects |

```sh
lake build Rule30.Crossing.Targets
python3 -m unittest discover -s tests -p test_target_switch.py -v
```
