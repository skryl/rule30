# A complete Twin instruction on a fixed pin

One Rule 30 installation emits both banks of the new
[Twin](../../double_relay_bobbin_track/twin/README.md) tape after a two-counter
instruction. A conditional decrement includes the test, sifting,
branch, relabeling and any necessary zero repair. All input and
output letters retain their ordinary nine-per-label Twin encoding.

For example, let label 0 decrement X and jump to 1 on success or 2
at zero. The [Spool](../spool/README.md) experiment gave the two
stages separately. Here the following are fixed-pin observations
from just one installation for each input.

| Old tape | Emitted tape, excluding terminator | Frames installed |
|---|---|---|
| 0 1 3 0 1 | 18 19 21 18 20 19 | 73 |
| 0 0 1 3 0 0 1 | 9 11 10 12 9 11 10 | 104 |

## Two independent timing choices

The stationary reader keeps every fourth frame starting at frame
zero, ignoring blanks. The two bits of the current offset mod 4
have different jobs.

1. For a decrement, install a blank for each ordered pair of tested
   tokens in the left bank, including pairs of a token with itself.
   With `k` tested tokens this adds `k²` frames. Squares mod 4 are
   0 for even `k` and 1 for odd `k`. Thus the low bit of the
   offset is exactly the branch and its upper bit is initially zero.
   Since `k = 2^x` for a decrement of X, odd means X was zero.
2. Each tested token adds two more blank frames immediately before
   its replacements. This toggles the upper bit without disturbing
   the branch. That bit selects which tokens survive the split.
3. Every letter carries all four local choices. A group of four
   consecutive frames lists the choices in order of incoming offset
   0, 3, 2, 1. The fixed reader therefore sees the correct one.
   Each letter uses two such groups for up to two output letters.

The header stores the old input at frames `4i+1`. The replacement
stream ends with four copies of a dedicated terminator, one of which
is read. For a halted input the terminator is the only selected
symbol. Increment uses just the local replacement.

[The exact tape proof](../../../Rule30/MovingReelSpindleTape.lean) includes
arbitrary interleaving and inert padding satisfying Twin's invariant.
[The instruction proof](../../../Rule30/MovingReelSpindleInstruction.lean)
establishes injectivity, equivalence to one or two controller sweeps,
the successor invariant and the terminator test.

## Cost and scope

For input length `n` and `m` labels the programmer needs at most
`B = n²+14n+8` frames. Each uses `W = floor(log₂(9m+1))+2` bits.
At site −17, bit `j` of frame `i` is present for three ticks from
`88(Wi+j)`. Outside `[−17−2816WB,−17]` the initial row agrees
with one fixed period-143 background.

The programmer installs alternatives and delays, without testing
parity or choosing a jump. The reader discards three of four frames.
Unselected alternatives also create real pulses. This timing method
does not give an all-ticks local halt alarm. No mechanism yet reloads
the selected tape for another instruction on the same orbit.

```sh
lake build Rule30.MovingReelSpindleInstruction
python3 -m research moving_reel_spindle --x 1
python3 -m unittest discover -s tests -p test_moving_reel_spindle.py
```

The replay checks every pin bit and four-cell report on the relevant
light cone, with `--full` for the complete finite patch.
