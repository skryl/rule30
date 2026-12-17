# Third-sweep issue at a fixed head

A second-sweep command appends **0001** behind every older record.
On the third sweep the tag system reads that 0001 and can issue
**11**. The Rule 30 simulation has a literal 0001 at the original
write and two local appearances of 0001 just before a third-sweep
alarm. Change only the last one of either late appearance on a
copy of the run. Both changes suppress that alarm forever.

## Three sweeps

Use the cyclic program `(01, 11, 00, 0001)`. For any binary word w,
start with the letters `01` followed by w and expand each letter b
to b010. End there. There is no appended sentinel. Command numbers
and ticks start at zero.

1. The first sweep generates 00 for every letter. A high letter
   also generates 01 immediately before its 00.
2. The opening 00 advances the phase to two. The following 01
   appends 0001 at command 4(|w|+2)+3. Once its accompanying 00
   passes, the queue is exactly the first-sweep records for w
   followed by that 0001. Every further ordinary issue goes after
   it. A populated slot can also issue 11, ending the test early.
3. If all older slots survive, the initial 0001 is at the front.
   The phase is either zero or two. Its fourth command issues
   0001 at phase three or 11 at phase one. On the first branch
   the entire pile of 0001 packets circulates indefinitely.

The tag proof uses the identity 0001 = 00 followed by 01.
It reuses the [Seam](../seam/README.md) source lemmas with one
extra formal blank letter. That blank and the associated 01 are
the four cells of the generated packet. No extra raw letter is
installed.

## Ordinary Rule 30 trajectory

At tick 76, sites 0 through 3 contain 0001. For zero-based letter
i of w the second-sweep response occurs at 108+54i+22. Put
T = 108+54|w|. If the mark first appears on the third sweep,
the following contacts occur on that one run.

| Tick | Sites | Observed bits |
| ---: | --- | --- |
| T+14 | 0 through 3 | 0001 |
| T+22 | 1 through 4 | 0001 |
| T+26 | 0 through 1 | First 01 |
| T+26 | 3 through 4 | 11 |
| T+27 | 0 | First missed odd beat |

Two consecutive lows at site 0 suffice to recognize the signal,
starting at the 01 contact. The same detector also recognizes
every earlier second-sweep mark. On the quiet third-sweep branch
the word at T+26 is 0001 on sites 0 through 3. Ordinary 0001
packets then recur every 18 ticks from T+108+14 onward. Every
odd beat remains high forever.

The two diagnostics reverse site 3 at T+14 or site 4 at T+22.
The earlier change turns the later 0001 into 0000. Each test by
itself restores the quiet 18-tick tail at T+108. Neither edit is
used by the ordinary run.

## Uniform installation and scope

The [Cycle](../cycle/README.md) templates receive the raw
letters in order. A high letter uses the odd template precisely
when the number of remaining letters is odd. This orientation
aligns every terminal contact, independent of the accumulated
phase. The initial east word is 1130 for even total length and
616 for odd. The terminal strip always has the following 54
even-tick bits, with one high tick after each bit.

```
1011101 01100100 1^35 0100
```

The [Cycle Live](../cycle_live/README.md) 8370-cell background
supplies the indefinite continuation. A western patch through
distance 20+8370(|w|+4) suffices. The eastern end is zero. The
installer uses no tag run, phase history or predicted mark time.

For w consisting of k ones followed by one more 1, the first
mark occurs at command 8k+25 and tick 54k+188. Replacing the last
1 with 0 yields a silent input of the same length. The two runs
have the same first k ordinary responses after tick 76. They use
the same 108-tick terminal strip and the same stationary detector.

The queue identity and issue indices are exact source facts.
The local packets, repeated phase storage, alarms and vetoes are
physical facts. A single parity register suffices here because
the circulating packets are identical. Matching tick 76 to a
later appearance does not prove transport of an independently
variable four-bit packet across all the intervening writes. The
one-cell tests establish causal control starting at T+14 and
T+22. A general writable FIFO and universality remain open.

## Checks

* [Source](../../../Rule30/ForwardLoomHarvestSource.lean) and
  [Queue](../../../Rule30/ForwardLoomHarvestQueue.lean) prove the tag path.
* [Code](../../../Rule30/ForwardLoomHarvestCode.lean) proves the fixed ends.
* [Visit](../../../Rule30/ForwardLoomHarvestVisit.lean) matches the physical
  contacts to the exact queue, issues and command numbers.
* [Veto](../../../Rule30/ForwardLoomHarvestVeto.lean) proves both diagnostic
  trajectories. [Result](../../../Rule30/ForwardLoomHarvestResult.lean)
  gives all three alarm equivalences.
* [Family](../../../Rule30/ForwardLoomHarvestFamily.lean) covers arbitrarily
  many prior writes and the common-length negative control.

Run `python -m research forward_loom_harvest 111` for a third-sweep mark
at tick 296. Try `110` for indefinite circulation or `01` for an
earlier mark at 184. Run `python -m unittest discover -s tests -p test_forward_loom_harvest.py`
for the replay suite, including all words through length four.
