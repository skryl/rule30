# Recover four Flare bits at one fixed cell

The [27-cell marker experiment](../flare_mark/README.md) has a second readout.
At link count zero, four readings of site 2 recover every bit of the
generated word across all sixteen replacements. Just two readings suffice
to confirm `0110` and reject all fifteen alternatives. The observer uses
the first double zero as its reference. It never compares an absolute date
or consults the queue position.

## One local trigger

Read site 2 each tick. Let `t` be the first tick of the first consecutive
pair `00`. Once found, ignore subsequent pairs.

* To recognize the flag, accept precisely when both samples at offsets
  93 and 94 from `t` are one.
* To recover the whole word, read offsets 272, 286, 299 and 339 from
  `t` in order. Apply the following lookup.

| Read | Word | Read | Word | Read | Word | Read | Word |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 0000 | 0110 | 0100 | 0000 | 1000 | 0001 | 1100 | 1011 |
| 0001 | 0101 | 0101 | 1101 | 1001 | 0010 | 1101 | 1001 |
| 0010 | 1010 | 0110 | 0100 | 1010 | 1000 | 1110 | 1111 |
| 0011 | 1100 | 0111 | 0111 | 1011 | 1110 | 1111 | 0011 |

Waiting for the first pair is unbounded. After it arrives, a finite-state
observer can count the indicated offsets and latch its answer. The observer
is passive throughout. The lead-up to the trigger can differ between words.

## Two ways to supply the data

**Live queue.** On the positive input the 27-cell installation writes
`0110` at tick 170 and site 2 first reads `00` starting at tick 1259.
Confirmation finishes at tick 1353. Full recovery finishes at tick 1598.
On the negative input there is never a pair. Separate diagnostic runs flip
any subset of the four just-written bits. The receiver now rejects every
nonempty change and recovers each altered four-bit word exactly. These
changes are interventions.

**Direct transmission.** Alternatively start at the write instant itself.
The 197-cell patch starting at site 9 has the least significant bit first,
a period-143 west background and zeros to the east. Use
`0x191e3b9ddc362a029db6404687d58dc244233a45cf52498d41` and replace sites
198, 197, 195 and 192, in that order, with the message. The west background
at site `8-j` is Flare bit `241-j`. The sixteen resulting initial rows agree
everywhere except these four sites. Each evolves autonomously. The same
observer recovers all sixteen messages exactly.

The direct sender starts with its data. Only the original positive live
queue generates the canonical word in this test. The result does not give
a repeatable receiver, a local recognizer for all possible queue traffic
or a solution for an arbitrary cyclic tag computation.

## Verification

`Rule30.Coupler.FlareMark.selective` and `recovery` prove recognition and
decoding under all diagnostic changes. `legitimate` and `control` cover the
original inputs. `fixed`, `literal`, `channel` and `recognizes` cover the
direct sender. The independent replay also compares the two column traces
at every sampled tick after the write.

```sh
lake build Rule30.CouplerFlareRadio
python3 -m research coupler_flare_radio
python3 -m unittest discover -s tests -p 'test_coupler_flare_radio.py'
```
