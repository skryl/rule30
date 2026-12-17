# Selector cells change when a register reads a command

[Run a selector](https://rule30.computer/#circuits?demo=programs&mode=selector&word=01)

Put a selector S at site 0 and a fixed zero at site 24. Both sites
would normally be 1 in the repeating `1110` pattern. If S is 0, the
first active register starts at 0. If S is 1, the first active register
starts at 24. The second choice gives the writing circuit **16 extra
ticks to rewrite its command once more** before the receiver arrives.

The data inputs C and A are two other individual cells. The two possible
encounters happen at different positions and times. Their selected
result can still be read at one common site and tick. Nothing outside
Rule 30 needs to choose the branch, move the register or copy the answer.

[Replay the selection](addressed.py) · [Read the Lean proof](../../../Rule30/Crossing/Route.lean) ·
[See how the two registers meet](../crossing/README.md)

## One changed cell, two paths

```sh
python3 -m research addressed 10 0 --fixed
python3 -m research addressed 10 1 --fixed
```

These two seeds differ only at site 0. Both begin with C = 1 and A = 0.
The default base delay is 3. Each writing round flips the mode because
A is zero.

| Event | S = 0 | S = 1 |
| --- | --- | --- |
| First active register | Site 0 | Site 24 |
| Writes before the encounter | 7 | 8 |
| Command read by the active receiver | `001110` at tick 112, site −62 | `101110` at tick 128, site −46 |
| Receiver output | 0 at tick 116, site −58 | 1 at tick 132, site −42 |
| Common sample at tick 132, site −42 | 0 | 1 |

Changing just the low output of the first write reverses the common
sample in either case. The `--flip` option runs this diagnostic.

## A fixed nonlinear output

For delay r ≥ 3 put C at j = −48r−30, A at j+6 and S at 0. Set
position 24 to zero. Fill the other sites between j and 90 with
repeating `1110`, with a 1 at each multiple of four. All sites outside
the patch are zero.

At tick t = 32r+36, physical site j+t is

```text
S = 0      NOT C
S = 1      C XOR A
both       (NOT C) XOR (S AND NOT A)
```

For C = 1 this is S AND NOT A. For C = 0 this is its complement.
The selector, the original command and the source data can all be
changed independently without changing any other initial cell.

The common sample has a separate proof. The earlier register is
already beyond the encounter at the common tick. Its output cannot
just be assumed to persist. Lean checks a 43-cell pattern after the
first 24 turns for each selector choice. It verifies a four-turn
return for every possible eight-bit continuation. Induction provides
the same 43 cells at the required checkpoint for every larger delay.
Together with 30 cells between the source and receiver, this gives
the full dependency interval of the final sample 36 ticks later.

## A longer selector word

```sh
python3 -m research addressed 10 1110100
```

Now each selector occupies a separate cell at position 24i. A final
zero marks the end. If the first zero is at index k, the active
register begins at 24k. Each leading 1 adds one physical rewrite to
the wait. The first zero determines the encounter at tick
32r + 16 + 16k and site j plus that tick.

A single cell detects the selected encounter. Every 16 ticks, sample
site j+6 plus the current tick. It equals A until the receiver arrives.
At that encounter it first becomes NOT A. Four ticks later the low
output is on the command's ray, at site j plus the current tick.
The replay follows this detector. It never needs the index to generate
the row or choose a path. For `1110100`, the first zero is at index 3.
With the default delay the encounter occurs at tick 160, site −14.

For a word of length n the finite patch extends through 24n+4.
The long-selector result allows every r ≥ 1. The fixed-time nonlinear
readout uses the separate, one-selector initialization above.

## Rule 30 can compute the selector itself

In a separate finite initialization, only sites 17 and 18 vary. Call
their values U and V. The bit at tick 11, site 11 becomes NOT U AND V.
It selects which receiver will arrive. No external action sets that bit.

```sh
python3 -m research addressed 01 --computed
python3 -m research addressed 11 --computed
```

When the computed bit is 0, the register reads at tick 59 and gives
0 at tick 63, site −15. When it is 1, the register reads at tick 75
and gives 1 at tick 79, site 1. Both runs give that same result at tick
286, site 208. Changing only the tick-11 selector reverses that common
sample. Use `--computed --flip` to check the single-cell intervention.

[Branch.lean](../../../Rule30/Crossing/Branch.lean) checks the two direct inputs,
the internally calculated selector, the chosen receiver, and the result
at both the selected and common times. This is one computed branch.

## What is proved

The statements are in `Rule30.PhaseReader.Memory.Route`.

| Theorem | Guarantee |
| --- | --- |
| `ready`, `blank` | Three direct input cells and a finite patch |
| `priority`, `first_zero` | An arbitrary word and a trailing zero choose the active receiver |
| `pass`, `selected` | Each skipped marker adds one actual command rewrite |
| `encounter`, `addressed` | Selected command and receiver output at the predicted physical sites |
| `detector` | The first change on one sampled ray identifies arrival |
| `fixed`, `nonlinear`, `routed` | One common sample and a causal test of the computed bit |

```sh
python3 -m research addressed 10 1 --fixed --verify
python3 -m unittest discover -s tests -p test_addressed.py -v
lake build Rule30.Crossing
```

The selector chooses how many times to rewrite the same command. A
longer word provides more possible delays. All choices still use one
command ray. We have no general mechanism for selecting among an
unbounded set of independently stored words, or for feeding the result
back as a fresh selector indefinitely.
