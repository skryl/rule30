# A fixed Bobbin receiver for a generated comparison

Two independent bits A and B select records X = 01000 and Y = 00100
on low and high, respectively. Run [Bobbin](../../forward_loom_bobbin/fifo/README.md)
on **A A B B Y** with one trailing zero. On these four inputs the
[Rule 30 installation](../../../Rule30/CouplerCrownBoard.lean) produces two
successive zeros at site 2 exactly when the source eventually empties.
No clock or moving observer is needed to recognize those two zeros.

## Source of the signal

Command numbers begin at zero. At [command 62](../../../Rule30/CouplerCrown.lean)
both initial sweeps are complete. The two bits determine the head
of a generated tape. A high causes an X write. A low skips it.

| AB | Head | First empty command | Recurrent state starts at | Period |
| --- | ---: | ---: | ---: | ---: |
| 00 | 1 | — | 53 | 10 |
| 01 | 0 | 254 | — | — |
| 10 | 0 | 264 | — | — |
| 11 | 1 | — | 0 | 5 |

The corresponding [physical sample](../../../Rule30/CouplerCrownArrival.lean)
is on the ordinary moving Queue tap 187. It occurs after launch 62
and by launch 63, strictly before 63 on a write. The same sample
returns every 2²⁶² ticks on that ray, with four consecutive zeros to
its east. A late copy after at least 2⁶⁸ repetitions reaches the
[growing terminal](../corridor_terminal/README.md). The terminal accepts
the live bit from the unmodified moving Queue. Its fitting procedure
keeps that entire upper ray and everything to its east at all times.

## Timing and limits

The [preparation](../../../Rule30/CouplerCrownTime.lean) uses a fixed spacer,
one independent increment for each high literal and an arbitrary
nonnegative common extension. It does not run the source or use the
comparison result. With P = 2⁷⁴ and U = 2¹⁸⁷, use

    S = U(2⁷¹+47) − 172851263031932406614325
    L = 33U − 3670128
    R = 33U − 3940769933033472
    D = (P(S + LA + RB) − 2)/33 + 2²⁶²r

The subtractions are the initial Queue launch age on 00 and its
two independent changes. The offset 47 aligns the waiting profile.
The two 33U terms select the phase of the later echo. **This geometry
encodes the two literals redundantly.** The reception date 33D+2 is
scheduled, varies with the input and can predict future exhaustion
before the actual empty launch. The construction does not discover
a last command, wait an unknown number of generations or address
general X/Y inputs.

For a low the [first two zeros](../../../Rule30/CouplerCrownResult.lean)
are at 605D+170 and 605D+171. A high protects the clock forever.
A diagnostic flip at the first genuine sample changes the delivered
bit. The resulting western strip can also change. Separately a flip
of just the delivered bit reverses the eventual alarm. The autonomous
comparison uses neither edit.

## Checks

```sh
lake build Rule30.CouplerCrownResult
python3 -m unittest discover -s tests -p test_coupler_crown.py
python3 -m research coupler_crown 01 --delay 10
```

The tests simulate all four source tapes, check integer timing and
replay a shortened terminal with matching inputs. The enormous
full orbits and the all-time quiet cases are covered by Lean.
