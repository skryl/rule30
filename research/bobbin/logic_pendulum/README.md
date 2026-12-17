# A clock, a one-bit signal and a five-way branch

Run the [five original rules](../../forward_loom_bobbin/fifo/README.md) on

    (0000100001100000010000010)^n 00001000011010000010000

for any n ≥ 0. The exponent denotes repetition. The entire installation
has **25n + 23 bits**. No controller or timing input is supplied later.

At each complete sweep boundary, including installation, sample the
third bit from the front and the eleventh bit from the rear. Number
sweeps starting at zero. The rear bit starts high. Until and including
its first low, the front bit follows **010 010 010 …**. At the low
itself a generated high at the front of the queue selects among four
different appendants. The fifth choice keeps the rear bit high and
continues with a new block of data. All five choices are made by
ordinary source commands, independently of observation.

The duration of the clock is unbounded across these finite inputs.
For any desired t, choosing n+1 divisible by
`5^(t−floor(t/3))` suffices for the rear bit to be high through sweep
t+1 and the front rhythm to persist through sweep t+2. The same
literal block and ending work for every t.

A precise dichotomy remains. Either the first low can occur after
arbitrarily many sweeps, or above some power of five the synchronized
clock runs forever. This study does not decide which case holds. The
low is a phase signal. It does not certify exhaustion. Samples are
taken at sweep boundaries, with different elapsed command counts
on different inputs. This is a result about the five-rule source,
with no Rule 30 observer assumed.

## An example

| n | n+1 | First low at sweep | Commands elapsed | Rule used by first high |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 1 | 2 | 44 | 4 |
| 1 | 2 | 2 | 90 | 0 |
| 4 | 5 | 3 | 354 | 0 |
| 9 | 10 | 3 | 710 | 1 |
| 24 | 25 | 6 | 3,671 | 2 |
| 124 | 125 | 7 | 21,597 | 4 |
| 624 | 625 | 9 | 140,369 | 0 |
| 3,124 | 3,125 | 11 | 864,105 | 0 |
| 15,624 | 15,625 | 12 | 4,723,187 | 3 |

The rows come from direct binary sweeps. The first four decision levels,
for factors 1, 5, 25 and 125, are also [checked in Lean](../../../Rule30/BobbinLogicPendulumCases.lean).
For instance, n=24 has front trace `0100100` and rear trace `1111110`
through sweep six. The next high is at position two from the front.
It uses rule 2 and appends `01000`.

## A self-generated repeated block

Keep the absolute residue of every high modulo five and the next write
residue. For example, at installation the next write is 3, and the
**entire** sequence of highs is (44023) repeated n+1 times.

Let C(B) denote the children of a block B when its entering cursor
is 3, and let d(B) count its threes modulo five. Only 3 changes the
cursor. Start with B = 44023 and k = 0. At the start of sweep t write
B(t), d(t), k(t) for these current values. Update as follows.

| Condition | Next block | Next k |
| --- | --- | --- |
| d(B) = 0 | C(B) | k |
| d(B) ≠ 0 | C(B repeated five times) | k+1 |

[Tap.bank and batch.next](../../../Rule30/BobbinLogicPendulumBank.lean)
show this is an exact description of the actual queue. Whenever
n+1 = 5^k(t) m, the state after t sweeps has write cursor 3 and
exactly m copies of B(t). Every copy contains a 3. At a step with
d(t)=0 each contains at least five threes.

For d(t) nonzero write m = 5q+r with 0 ≤ r < 5. One sweep produces

    cursor = 3 + r d(t) modulo five
    data   = q copies of B(t+1), then C(B(t) repeated r times).

When r=0 the entire state has returned to the same repeated form.
All data are descendants of the previous tape. The formula is
[Tap.add and renewed](../../../Rule30/BobbinLogicPendulumFlow.lean).
The auxiliary recursion computes a description of the runs without
feeding anything into them.

## What the two physical bits mean

The exact statement in [Tap.exact](../../../Rule30/BobbinLogicPendulumSignal.lean) is

    rear high at all sweeps 0 through t+1
       if and only if 5^k(t) divides n+1.

Every B(t) ends in 4023. Its children at entering cursor 2 form
4023 again. An erroneous cursor translates this marker, changing the
next binary appendant. At offset eleven from the rear the unshifted
marker gives a high and all four other translations give a low. This
accounts for the extra sweep between the cursor change and the signal.

At the front, cursor 3 regenerates the sequence of blocks
`4 → 01 → 30 → 4`. Their binary appendants start with
`00110`, `1000000100` and `010000`. The third bits give the oscillator.
The command that uses its next high is [proved explicitly](../../../Rule30/BobbinLogicPendulumBranch.lean).
At sweep t+2 the queue begins with exactly t modulo three zeros, then
a one. That one uses the rule

    (3 + m d(t) + (t modulo three)) modulo five.

Its appendant goes to the rear. At every active step, m modulo five
therefore selects five distinct binary words. Four choices cause the
first low at exactly t+2. The remaining choice renews the bank.

The proof also gives [a separate installation](../../../Rule30/BobbinLogicPendulumClock.lean)
whose actual write cursor cycles 3,3,4 until the same error date.
Both forms arise by cutting the word 40234 at different places. For
a word AB entered at p, the rotated state starts at the exit from A
and contains B followed by the children of A. Whenever the whole word
returns p it rotates in exactly this way again on the next sweep.
At the first mismatch the jump of the whole word is precisely the
rotated cursor error. See [Cut.next and agrees](../../../Rule30/BobbinLogicPendulumCut.lean).

## The remaining alternative

[Tap.result](../../../Rule30/BobbinLogicPendulumResult.lean) proves
one of the following.

* For every k there is a strictly ordered decision date for that
  power of five. Every input eventually shows the low. Its first date
  identifies the exponent of five dividing n+1, and the selected rule
  distinguishes the next nonzero base-five digit.
* There is a finite K ≥ 4. All smaller exponents have their decision
  dates, and exactly those n with `5^K` dividing n+1 keep the rear
  high forever. On those inputs the front clock is permanent, the
  tape never empties, and after reaching K any number of copies of
  the active block evolve synchronously.

The first case would give an unbounded sequence of genuine branching
levels on a fixed template. The second would give permanently active
finite installations. Neither case by itself supplies a universal
source compiler.

## Reproduction

```sh
lake build Rule30.BobbinLogicPendulumResult
python -m unittest discover -s tests/python/bobbin -p test_bobbin_logic_pendulum.py -v
```

The tests replay literal binary sweeps, compare short runs against
individual commands and verify the full five-way choice through
six decision levels. They check eight levels by the block recurrence.
