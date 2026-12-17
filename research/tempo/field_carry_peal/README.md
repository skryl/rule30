# The first lost period on the reporting column

Take a word w of m bits. Prepend a zero and replace every bit b
by the three letters 10b. Give this word of length 3m+3 to the
[Chime](../field_carry_chime/README.md) literal constructor and use
its same 32-phase table. The installer reads position four in
each 32-letter data block, with no source execution.

Two observers at site **−8720** each detect whether the source
ever reaches an occupied phase 25.

* Compare the current bit to that 447663 ticks earlier, starting
  when both bits exist.
* Watch for the completed pair of Oak words as in Chime.

If w is all zeros, the entire column begins on an oscillator of
least period 447663. The generated tape grows without bound and
the source commands keep receiving two-contact Queue tests.
Neither observer fires. If the first one is at zero-based index
n, the following dates are exact.

| Event | Date |
| --- | --- |
| First marked command in the literal source | 288 m + 473 + 64 n |
| First raw failure on the stationary column | 738907 + 447663 n |
| First marked physical reply at −1066 | 747206 + 447663 n |
| First completed stationary report | 786624 + 447663 n |

Every tick before the first failure matches the silent carrier.
The first failure is an advance indication, 8299 ticks **before**
the marked reply. The completed report follows the reply by
39418 ticks. The two dates at the stationary sensor differ by
47717 ticks. The first loss and the first report characterize
one another at this fixed delay.

## Why the raw failure is exact

The common operand primers agree on bits 0 through 759 and differ
on bit 760. The two preparations therefore disagree at site −1522
and agree at every higher site in that preparation. This statement
allows arbitrary unread continuations. If k is the first differing
operand in two infinite streams with the same starting selector,
the rightmost initial difference is exactly at

```
−149221 k − 1522.
```

It moves to the right one site per tick. In the three-letter
code the first differing operand is k = 3n + 5. At its second
launch the two heads are both high, exactly the first marked one.
Although the period comparison sees the moving difference before
the mark, the stationary word test reports the actual reply.
The period test uses one lag and no absolute launch times.

## Fixed exterior and limits

For each fixed number d of extra turns one pair of exterior
periods suffices for all lengths and inputs. Keep the programmed
western strip of width 149221(3m+4+d) against the infinite quiet
carrier, adjusting the encoded width to an integer number of
carrier periods. The east is blank above site one. The eventual
western period exists by the stream recurrence. Its explicit bits
were not enumerated. The inverse computation gives a terminating
formula for each required coordinate.

All two-contact tests and their reports through turn 3m+3+d
are preserved. A quiet input installs the genuine infinite
carrier and continues testing forever. For a marked input the
fixed-exterior proof controls the first events and that prefix.
It leaves subsequent behavior open. The uncut Chime version
covers the whole run with a possibly input-dependent western
period. This code recognizes whether a one occurs. It demonstrates
arbitrarily late physical period loss and the coupled tag report,
with a regular language and a single physical state bit.

Import `Rule30.CompassBellCrestTempoFieldCarryPealTests`.
In `Queue.Flare.Carry.Peal` see `leading`, `arrival`, `breaks`,
`Start.dates`, `complete`, `combined`, `encoded`, `contacts`,
`markAt` and `reportAt`.

```sh
make preload_fast orbit_fast
python3 -m research compass_bell_crest_tempo_field_carry_peal 1
python3 -m unittest discover -s tests -p test_compass_bell_crest_tempo_field_carry_peal.py
```

The replay independently steps the literal table and reads the
whole required column through 41000 ticks after the start of the
last requested turn. It uses the finite cone only. On the one-bit
inputs this compares seven complete job installations, finding
source command 761 and first failure 738907 on the positive run.
