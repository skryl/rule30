# Storing a bit east of the travelling register

A Rule 30 [March](../march/README.md) station can write its own
output beyond its ordinary 13-cell register, hold it for any number
of passes, and bring it back into the register. The next round
consumes the bit physically returned by the previous one.

Each pass takes 26 ticks and moves the origin 13 sites west.
Words below are hexadecimal with the westernmost site in the low
bit. The first two columns are the two possible values **after**
the requested copy or inversion.

| Stage | Zero | One | Width |
| --- | --- | --- | --- |
| Transfer from the input port | 12d2 | 17d2 | 13 |
| Store | 798f7 | 598f7 | 19 |
| After an odd number of waits | 798f7 | 7d8f7 | 19 |
| After an even number of waits | 798f7 | 598f7 | 19 |
| Sense and return to the port | 061d | 161d | 13 |

The two stored states agree on all **14** cells starting at the
moving origin. At every even wait count they agree on **17**.
The changing cells sit at offsets 14 and 17. A single sense command
reads either phase. The output words differ only at offset 12.

During a separate [causal test](../../../Rule30/MovingReelMarchCacheEdit.lean),
toggling one cell after any number of waits reverses the final
reading, even with arbitrarily many waits to go. The edit is at
offset 17 for even counts and 14 for odd counts. The ordinary
computation runs without any such intervention.

## Physical instructions

[Drive](../../../Rule30/MovingReelMarchDrive.lean) prepares a western field
from the command stream alone. At each pass the 13 cells at
−13 through −1 are the arm. Site −14 follows the west trace.
The low trace specifies site −13 whenever site −14 is zero.
The earliest sample occupies the low bit.

| Command | West | Arm | Low |
| --- | --- | --- | --- |
| Transfer unchanged | 3529f5a | 14b5 | 804001 |
| Transfer inverted | 34b1f5a | 14b5 | 84c001 |
| Store | 2b12080 | 74 | 81c7c |
| Wait | 3563e54 | 87 | 800023 |
| Sense | 4ad550 | 82 | 201220e |

The [width-changing checker](../../../Rule30/MovingReelMarchCache.lean)
admits both choices of the next eastern cell at every tick,
merging equal words. The [pass proofs](../../../Rule30/MovingReelMarchCachePass.lean)
verify the table and western interface by kernel reduction.

For a wait count k, one round takes 26(k+3) ticks. If the current
origin is at site x, the bit at x+12 is copied or inverted onto
site x+12−13(k+3). The [loop theorem](../../../Rule30/MovingReelMarchCacheLoop.lean)
proves this indefinitely. The two input choices differ only at
site 12 and share an eventually periodic western field. Its period
may depend on the chosen repeating program. The east may be blank.

[Finite runs](../../../Rule30/MovingReelMarchCacheSeed.lean) of any number
of rounds use the same period-143 western background and a blank
east. With m passes all initial changes fit between −845m and 12.

This is one reusable stored bit. The delay and the choice of
operation come from the prepared command stream. A growing queue
of independently writable values and a live selector for its
operations remain open.

## Checks

```sh
lake build Rule30.MovingReelMarchCacheEdit
python3 -m research moving_reel_march_cache 2 3 --invert --full
python3 -m research moving_reel_march_cache 7 6 --invert --loop --edit 2 3
python3 -m research moving_reel_march_cache 127 4 --loop --bit 1
python3 -m unittest discover -s tests -p test_moving_reel_march_cache.py
```

With `--loop`, the round count determines only the replay horizon.
The `--edit` indices are the zero-based round and the number of
waits already completed in that round.
