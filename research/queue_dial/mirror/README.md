# A generated head at an identical date and site

[Mirror](../../../Rule30/QueueDialMirrorResult.lean) uses the same public
path as [Glide](../glide/README.md). A single binary phase of the
western background masks the queue. Each command's first unequal
pair gives the **unmasked** head directly. Only after that choice,
the first cell of the next block supplies the mask again for the
write. The observer carries no mask from one command to the next.

The reader still uses a public clock, an external phase pulse,
two unbounded widths and cyclic rule selection. The pulse offset
carries the masked queue. The mask accounts for just one bit of
uncertainty. Neither the pulse transport nor the Penta report
calendar is implemented as a fixed local signal.

## Same phase, different answer

Use the cyclic table `11, 00`. Both inputs have the same initial
masked word `01`. Let B(j) mean `2^(j²)`.

| Quantity at command 2, counting from zero | Input 01 | Input 10 |
| --- | ---: | ---: |
| Generated queue | 00 | 11 |
| Masked queue | 00 | 00 |
| Front and rear widths | 1,024 and 65,536 | 1,024 and 65,536 |
| Active rule | 0 | 0 |
| Entry tick | B(52)+38,912 | B(52)+38,912 |
| Failed comparisons | 5 | 5 |
| Selected raw pair | 10 | 01 |
| Physical mask reading in block 58 | 0 | 1 |
| Source outcome | Empty at command 4 | Runs forever |

The [shared-contact theorem](../../../Rule30/QueueDialMirrorShared.lean)
checks the two selected cells at ticks B(57)+43,008 and
B(57)+45,056. Both sites are exactly 57 cells behind the tick.
The first raw bit is high precisely on the terminating input.
[Trial](../../../Rule30/QueueDialMirrorTrial.lean) proves the other input
runs forever by a four-command cycle. Both initial bits have
already been consumed.

This rules out a decision function of the current absolute date,
both widths and number of skipped rays on this table. Earlier
observations can differ. The two examples do not share their
entire histories. This small table illustrates the mechanism.
The general reader theorem also covers all inputs of the fixed
Penta compiler and arbitrarily late report retries.

## Where the difference lives

The [installation](../../../Rule30/QueueDialMirrorClock.lean) consists of
the literal input followed by `01`, with zeros east and one fixed
period-six word west. Let m be the first input bit. Move the patch
west by another nine cells when m is high. The common displacement
is a multiple of six determined from lengths. The nine extra cells
reverse every bit of the unshifted western reference

```
sky(i) = ((4+i) mod 6 ≥ 3).
```

In the moving frame the isolated [period-six background](../../../Rule30/QueueDialMirrorWest.lean)
goes blank after seven ticks. For every dyadic time difference
there is a change sufficiently far west. This supplies a well-defined
rightmost change at every rank. On a fixed ray, periodicity comes
from the finite suffix extending east to the blank tail.

## Reading and writing

The public path is at site t−j for B(j) ≤ t < B(j+1). A comparison
takes the two cells at four and six front laps after the phase pulse.
If they agree, shift the pulse by the full public block length and
repeat. At the first disagreement the logical bit is high precisely
when the earlier sample equals sky(−j).

To see why, write c for the masked head, v for the masked tail and
H for the front width. After removing the block origin, the age of
the earlier sample is

```
2H × (5 + c + 4 body(v)).
```

At the selected ray the bit flips every 2H ticks, and its initial
value is sky(−j) XOR m. The two mask contributions cancel in the
comparison. [Signal](../../../Rule30/QueueDialMirrorSignal.lean) proves the
head decision, including silence on every attempted earlier ray.

At the very start of the next block, periodicity restores the
initial bit on that next ray. Compare it with sky(−j−1) to recover m.
[Search](../../../Rule30/QueueDialMirrorSearch.lean) proves this sample
falls strictly between the second reading and the transported pulse.
[Cycle](../../../Rule30/QueueDialMirrorCycle.lean) uses the masked head to set
the deletion delay and the actual head to choose the appendant.
Each written symbol is masked using that restored bit.

## Verification

```sh
lake build Rule30.QueueDialMirrorResult
python3 -m research queue_dial_mirror
python3 -m unittest discover -s tests -p test_queue_dial_mirror.py
```

[Two finite tap checks](../../../Rule30/QueueDialMirrorTaps.lean) use packed
suffixes at 256 and 2,048 ticks. The [replay](queue_dial_mirror.py)
uses full integer dates and [proven period reduction](../../../Rule30/QueueDialMirrorBudget.lean)
before independent AVX-512 sampling. The [tests](../../../tests/python/queue_dial/test_queue_dial_mirror.py)
also check direct repeats on the translated installation and all 36
combinations of two-bit inputs and two rules of length at most one.
No native run through B(57) is claimed.
