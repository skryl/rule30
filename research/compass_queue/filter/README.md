# What can a finite-state halt indicator see?

A receiver samples the same absolute site on every tick of the
[Queue](../overview/README.md) computation. It can retain state between
ticks. Each state and bit can select any next state or emit a final
alarm. It receives no clock, input length, calibration sequence or
second trace.

**Three memory states cannot recognize the marked pilot at site zero.**
The pilot has appendants `10`, `01`, and the empty word. It marks a
one during the third instruction. Compare the two inputs below.

| Input | Marked? | First 31 readings at site 0 |
| --- | --- | --- |
| `0` | No | `0111001101010110111100000110100` |
| `001` | Yes | `0111001101010110111100000110100` |

Every exact receiver must stay silent through those readings and
still be capable of emitting later. Six three-state transition tables
can still do this after 30 readings. After the 31st, none can.
This allows arbitrary initial states and counts the alarm separately.

The same three-state exclusion holds at pilot sites 13, 14 and 20.
A separate example at site zero uses the one-rule program appending
`1` and the ordinary empty-tape criterion. Here `00` halts, `0001`
runs forever, and both begin with `01110001100110100101111101`.
The [short-window obstruction](../alarm/README.md) covers every
absolute site for that program but has different memory assumptions.

## A necessary condition for any fixed table

A state is **live** if some finite word can make it emit. Once no
such path remains, the receiver is permanently silent. On a prefix of
observations consistent with both answers, an exact receiver has to be
live. It cannot have emitted already.

Suppose the receiver has n live states. Then one word of length at
most **n(n+1)/2** drives every possible starting state out of the
live set. Start with k distinct live possibilities. A shortest path
from any of them to an alarm uses at most n−k+1 letters. Its internal
states cannot repeat or visit another starting possibility, by
minimality. Apply that word to all k possibilities. At least one
is gone and others may merge. Summing the bounds proves the result.

Consequently one short word is absent from *all* observation prefixes
still consistent with both answers. The witnesses for different words
may use different inputs. At a common observation history the starting
state is known, so some continuation of length at most n is absent.
For k possible live states this bound is n+(n−1)+...+(n−k+1).

These results apply to arbitrary observation alphabets. The following
specialization works for **every** cyclic table, every choice of marked
instruction and every fixed absolute site i. A reading can even be a
fixed function of the entire half-line from i rightward.

1. Extend any unmarked input w by at least one zero and then a one,
   chosen to occupy the marked instruction. During the initial pass
   all appended symbols stay behind the original tape.
2. The rightmost initial difference is exactly Queue tap `3|w|+2`.
   It travels right at unit speed. Every observation strictly before
   it reaches i must be consistent with both answers.
3. One short word must therefore be absent throughout all these
   prefixes on all unmarked inputs. This gives a test for candidate
   detector sizes without simulating source halting for arbitrary
   future programs.

There is also an infinite form. Take any infinite bit sequence whose
every finite prefix gives an unmarked run, such as all zeros. At every
fixed position the compiled rows stabilize as prefix length increases.
The same short word must be absent everywhere in time on **every**
such limiting trajectory. Each finite observation has matching
finite-patch inputs with opposite answers. The limit row is a proof
device and need not itself be a permitted finite-patch encoding.

These are necessary conditions. They leave larger filters, other sites
and direct halt signals for a designated universal program open.

## Verification

* [Live-state bound](../../../Rule30/CompassQueueFilter.lean) and
  [common prefixes](../../../Rule30/CompassQueueFilterTrace.lean)
* [Marked extensions](../../../Rule30/CompassQueueFilterMark.lean) and
  [limit rows](../../../Rule30/CompassQueueFilterLimit.lean)
* [4,096 tables](../../../Rule30/CompassQueueFilterThree.lean) and
  [fixed-site readings](../../../Rule30/CompassQueueFilterSight.lean)
* [Pilot and one-rule examples](../../../Rule30/CompassQueueFilterPilot.lean),
  [verified frame jumps](../../../Rule30/CompassQueueFilterJump.lean) and
  [the pilot at zero](../../../Rule30/CompassQueueFilterSite.lean)

The kernel checks all tables in parallel using bit masks. For the
site-zero pilot pair five blocks of 524,288 ticks prepare the first
row up to its final one-tick phase. A return on 47 right-moving
diagonals relates the second row to it. Every finite calculation
feeds into a proof for all future times.

```sh
lake build Rule30.CompassQueueFilterLimit Rule30.CompassQueueFilterSite
python3 -m unittest discover -s tests -p test_compass_queue_filter.py
python3 -m research compass_queue_filter --backend auto
```

The Python replay constructs the exact right suffix covering each
requested light cone, then samples it with the ordinary orbit runner.
It enumerates transitions independently of the Lean masks. The
`--direct` option disables phase reduction, including a preparation of
220,725,249 ticks for the marked pilot input.
