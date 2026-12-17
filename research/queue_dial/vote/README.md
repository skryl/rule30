# A generated Queue head supplies a three-cell vote

Three independent bits choose a cyclic queue input. After arbitrarily
many earlier writes and deletions, the real generated head
appears at the last cell of a [Canal Poll](../../watch_head_canal/poll/README.md).
The other two controls are prepared alongside it. Two or more active
inputs launch a westbound packet. A single defect locks the sender and
the undisturbed branch stays quiet. A three-sample detector at **site
zero** reports exactly when the source empties.

The contact is still prepared for one source command. Its physical
tick, location and western history through the receiver are common to
all eight inputs. The moving strobe period varies with the input. The
encoder sets up the three controls by rewinding from their contact
values. Only the highest control has been identified with a generated
Queue head. This is a restricted majority circuit.

## The source

Use the cyclic table `(1, 01, 0)`. For any m at least 127 take
the initial word `(001)^(3m) c0a00b01` with independent bits a, b,
c. The leading frames append exactly 3m zeros. The final eight
symbols append a one if c is high, one zero per high in a and b,
and finally `01`. After the first 3m generated zeros have also been
consumed, the phase is two and the tape consists entirely of
generated symbols. The command number is K = 12m + 8.

| abc | Tape at K | Subsequent behavior |
| --- | --- | --- |
| 000 | 01 | Productive period-three loop |
| 001 | 101 | Enters the loop |
| 010, 100 | 001 | Enters the loop |
| 011, 101 | 1001 | Empties in six commands |
| 110 | 0001 | Empties in five commands |
| 111 | 10001 | Empties in eight commands |

On every branch the head at K equals c. A high head alone is
insufficient to report exhaustion. For example, 001 returns to the
loop. A low can also precede exhaustion on 110.

## Physical contacts

Let T be twice the product of the eight positive odd strobe counts
from initialization through the launch of K. These counts come from
the closed form for the generated tape and the initial Binary age.
The encoder uses the same T for the whole cube. A run with strobe
count u has period T/u. Its extra factor beyond two is odd, so all
the moving tap addresses are preserved. The detector at zero needs
neither u nor T.

At T put d = 41(T + 15). The following three cells are the only
differences between any of the eight entire rows at that instant.

| Site | Value | Role |
| --- | --- | --- |
| d + 24 | complement of a | Prepared control |
| d + 30 | complement of b | Prepared control |
| d + 41 | c | Genuine generated head on the moving Queue tap |

A successful vote first produces 01 at d after 156 ticks. Another
129 ticks later the standard packet reaches d − 41. Station zero
sees its first 01 at T + 156 + 129(T + 15). Its first vertical
`000` ends one tick later. All four unsuccessful inputs retain
the original clock forever. The zero mask uses an eastern lock
beyond the Poll margin.

Set any one of the three cells at T on a diagnostic copy. The
complete future is then that of the corresponding alternative and
the **whole** site-zero trace agrees, even before the edit. Clearing
the generated high erases the phase-two high parse. It prevents all
alarms on 011 and 101. On 111 the other two controls still win.
No actual run needs an edit.

## Verification

[Vote](../../../Rule30/QueueDialVote.lean) proves the source, [Time](../../../Rule30/QueueDialVoteTime.lean)
the common horizon, [Contact](../../../Rule30/QueueDialVoteContact.lean)
the three sites and [Clock](../../../Rule30/QueueDialVoteClock.lean)
the moving address. [Signal](../../../Rule30/QueueDialVoteSignal.lean)
proves packet transport, prehistory and permanent silence.
[Encoding](../../../Rule30/QueueDialVoteEncoding.lean) gives the fixed
periodic exteriors. [Result](../../../Rule30/QueueDialVoteResult.lean)
collects the true launches, raw tap and single-site interventions.

```sh
lake build Rule30.QueueDialVoteResult
python3 -m research queue_dial_vote
python3 -m unittest discover -s tests -p 'test_queue_dial*.py'
```

At m = 127 the common contact tick has 12,300 binary digits.
The Python reference runs the cyclic source and timing arithmetic,
then independently checks all eight physical responses at a sample
ray depth. Lean handles the actual deep Queue addresses, inverse
setup and all ordinary ticks.
