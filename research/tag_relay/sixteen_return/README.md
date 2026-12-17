# All sixteen guarded packets return to the same four sites

A fixed Rule 30 control carries all sixteen [Holly Four](../../hidden_tile/holly_four/README.md)
packets east, collects their distinct arrival times into spatial messages,
and sends those messages back into ordinary Holly Four storage.
Read sites **1, 7, 19, 26** in that order at ticks **1 and 7,435**.
All sixteen input words give different output words.

The initial patch has 8,251 sites, from −7,434 through 816. Only the
original packet field at sites 0 through 29 depends on the input. No
one observes the eastbound arrival to decide what to write next.
The receiver, the landing and the future western continuation are
chosen before the first tick. The two exterior half-lines can be
arbitrary for this finite experiment.

| Phase | Input | Delay | Returned phase | Output |
| ---: | :---: | ---: | ---: | :---: |
| 0 | 0110 | 7 | 15 | 1111 |
| 1 | 1001 | 15 | 9 | 1000 |
| 2 | 0001 | 19 | 14 | 0011 |
| 3 | 1110 | 17 | 12 | 0101 |
| 4 | 0100 | 5 | 4 | 0100 |
| 5 | 1010 | 8 | 13 | 1011 |
| 6 | 0000 | 14 | 11 | 1100 |
| 7 | 1101 | 10 | 5 | 1010 |
| 8 | 0111 | 1 | 8 | 0111 |
| 9 | 1000 | 3 | 10 | 0010 |
| 10 | 0010 | 18 | 1 | 1001 |
| 11 | 1100 | 16 | 6 | 0000 |
| 12 | 0101 | 6 | 2 | 0001 |
| 13 | 1011 | 0 | 0 | 0110 |
| 14 | 0011 | 13 | 3 | 1110 |
| 15 | 1111 | 11 | 7 | 1101 |

## One uninterrupted orbit

1. Use the [guarded launch](../sixteen/README.md) at distance 524.
   The 1,241-cell receiver is at sites −876 through 364 at tick 6,214.
   The first low on the arrival schedule occurs at tick 6,214+9d,
   site 365+11d for delay d.
2. For the next 985 ticks the western pair of the moving receiver
   follows exactly the same sequence for every phase. This permits
   one preloaded western continuation for all inputs.
3. At tick 7,199 read the 38-cell message beginning at site 109.
   The first eight cells already distinguish all sixteen cases. The
   landing consumes a larger window to keep working with arbitrary
   material on its eastern side.
4. Insert two leading zeros in the initial receiver continuation.
   After one further tick, command 293701 and seventeen copies of
   431285 return the packet to site 0 at tick 7,434. The four raw
   taps display the returned word one tick later.

The landing can feed any prescribed western continuation. To add
k ordinary Holly Four spins, use distance 524+6k and the matching
control. A return to site 0 now takes 7,434+73k ticks. Add k modulo
16 to the returned **phase** in the table before reading the bits.

**Limit.** The initial east side needs the common guard through site
816. The final store guarantees the ordinary 29- or 30-cell packet.
It does not restore that guard. The theorem supplies one full return
and a physical continuation. Repetition of this launch and unbounded
queue storage remain open.

## How the receiver was checked

The [shared pulse receiver](../../hidden_tile/holly_receiver/README.md) propagates
a known prefix and a set of five-bit endings. Here the search uses
six-bit endings and retains arrivals that differ even on the low byte.
For the chosen receiver the six-bit check leaves at least 45 known
cells after 985 ticks. It suffices to claim 38. The finite verification
tracks all 64 possible endings simultaneously, with one 65-bit row of
a Boolean matrix per ending. Each row marks the allowed next endings.
The extra bit aligns the diagonal with a repeated 64-bit mask.

* [Ending](../../../Rule30/TagRelaySixteenEnding.lean) and
  [Matrix](../../../Rule30/TagRelaySixteenMatrix.lean) verify the six-bit
  transition and its parallel checker.
* [Capture](../../../Rule30/TagRelaySixteenCapture.lean) and
  [Arm](../../../Rule30/TagRelaySixteenArm.lean) turn those checks into a
  receiver for a general family of phase-93 arrivals.
* [Message](../../../Rule30/TagRelaySixteenMessage.lean) and
  [Chart](../../../Rule30/TagRelaySixteenChart.lean) verify this particular
  receiver and its sixteen independent branches.
* [Land](../../../Rule30/TagRelaySixteenLand.lean) proves the conversion
  back into the ordinary moving packet.
* [Return](../../../Rule30/TagRelaySixteenReturn.lean) proves
  `Flight.arrived`, `Flight.returned`, `Flight.rotate` and
  `Flight.fixed`. [Finite](../../../Rule30/TagRelaySixteenFinite.lean)
  supplies the two-exterior encoder and `all_inputs`.

The [message checker](tag_relay_sixteen_message.py) recomputes the
six-bit certificates. The [raw replay](tag_relay_sixteen_return.py)
evolves one initial row per input, checking the launch, arrival, message,
landing, western suffix and final taps.

```sh
lake build Rule30.TagRelaySixteenFinite
python -m research tag_relay_sixteen_message
python -m research tag_relay_sixteen_return
python -m research tag_relay_sixteen_return --spins 3
python -m unittest discover -s tests -p 'test_tag_relay_sixteen_*.py'
```
