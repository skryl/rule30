# A Flare receiver can miss twice

Every [resting Flare entrance](../flare_port/README.md) obeys the
same bound, with arbitrary data to its east. **Before the first catch,
a qualified arrival can miss only at ticks 9 and 20.** Thus three
distinct qualified arrivals force a catch by the third. If the first
two visits pass without a catch, a single later arrival suffices,
regardless of the waiting time. No assumption about an earlier opening
is needed.

## Which signals count

Let a = 9 + 13n for any n ≥ 0. Use the Flare exterior to the west of
a and the nine bits `000111100` at sites a through a+8, in increasing
site order. All higher sites are free.

* Sites a−6 and a−3 both low qualify the visit.
* A low at a+10 on a qualified visit is an arrival.
* A low at a+9 on the same tick gives a catch.

Until a catch, the visits occur at 11j + 9. With n = 0 the two
qualifiers are at sites 3 and 6, the data at 19 and the gate at 18.
The first catch at t forces the first missing high at site 2 at
t + 30 + 26n. It completes the first consecutive zeros there.
The physical observer only needs site 2 and its previous bit.

The theorem concerns arrivals at the receiver. A distant transmission
that fails to produce a qualified low is outside the count. In
particular, the theorem alone gives no transport guarantee from a
moving cyclic tag head.

## Why a later low cannot miss

Suppose a visit j ≥ 2 is reached with no previous catch. Start a
window at tick 11(j−2). The resting entrance and the earlier misses
imply the [Port waiting invariant](../../../Rule30/CompassQueueFlarePortReady.lean).
Track 18 bits from a+5 through a+22. Site a+4 supplies the known
western input. At every step allow either eastern neighbor, even
when those arbitrary choices could not all come from one orbit.

The [Lean certificate](../../../Rule30/CompassQueueFlareResendLimit.lean)
starts at the end of this 31-tick window with the set of prefixes
where a low at a+10 implies a low at a+9. Each backward step keeps
the prefixes whose two possible successors both pass. At relative
ticks 9 and 20 it also accepts prefixes that already caught a pulse.
The initial set includes every legal waiting prefix. A
[trace argument](../../../Rule30/CompassQueueFlareResendTrace.lean) transfers
the calculation to the actual row. The [sliding window
proof](../../../Rule30/CompassQueueFlareResendTwo.lean) then covers arbitrarily
late attempts.

The independent [Python check](compass_queue_flare_resend_limit.py)
works forward. With the same free upper bit, there are 757, 256 and
zero possible isolated-data prefixes at relative ticks 9, 20 and 31
after excluding earlier catches. These counts are possibilities
in an overapproximation. The zero proves exclusion.

## Sharpness and generated traffic

The [consecutive example](../../../Rule30/CompassQueueFlareResendThird.lean)
puts packed `0x21e78` at a, low bit first, with zeros beyond. All
three visits have data low. The first two miss, and the third is
caught at tick 31. This attains the maximum number of misses.

The second example uses the [Resend](../flare_resend/README.md)
one-rule program. The two inputs differ only at site 31 when n = 0.
The first low at 9 is a shared startup transient. The second low
at 20 depends on the input. The high input produces a new high at
site 120 at tick 98. A diagnostic copy flips just that generated
head after the two misses.

| Initial patch or diagnostic | Qualified arrivals up to first catch | Catch | Site 2 first `00` ends |
| --- | --- | ---: | ---: |
| `0x21e78` | 9, 20, 31 | 31 | 61 |
| `0x71cc878` (input 0) | 9 | Never | Never |
| `0x75cc878` (input 1) | 9, 20, 702 | 702 | 732 |
| Input 1 with generated bit flipped at 98 | 9, 20, 2110 | 2110 | 2140 |

Times in the table use n = 0. The diagnostic moves the third arrival
by 1,408 ticks. Neither ordinary run uses interventions. Lean checks the
[physical taps](../../../Rule30/CompassQueueFlareResendExample.lean), the
[ordinary traces and permanent silence](../../../Rule30/CompassQueueFlareResendSharp.lean)
and the [edited suffix from tick 99](../../../Rule30/CompassQueueFlareResendSharpEdit.lean).
The replay also checks the full history across the edit.

The source marks a high and copies it indefinitely. This is a
restricted retry example. The zero queue becomes empty and remains
silent. A general intrinsic queue-exhaustion detector is still open.

## Replay

```sh
make orbit_fast
python -m research compass_queue_flare_resend_limit
python -m research compass_queue_flare_resend_limit --station 13
python -m unittest discover -s tests -p 'test_compass_queue_flare_resend*.py'
lake build Rule30.CompassQueueFlareResendSharpEdit
```
