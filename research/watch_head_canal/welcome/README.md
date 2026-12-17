# Welcome — a five-zero alarm and an automatically rearmed station

Watch **site 73 on every tick**. Report five consecutive zeros.
Every four-bit word occurs on its undisturbed 137-tick clock, and
five zeros never occur there. This is a shortest consecutive test
at this column. Once the five zeros arrive, the station returns to
its normal phase before a later missing high sends a fresh packet.

The **receiver** needs no time, distance, queue reader or second
column. The [Landing sender](../landing/README.md) still
selects a single visit and prepares for its date. Detecting an
unknown halt from a single finite installation is open.

## What happens on an arrival

Let t be any tick with a westbound [Steer](../../quick_library/steer/README.md)
marker at site 95 aligned to the clock, so `95 − 25t` is divisible
by 137. Assume site 73 had its ordinary trace at all earlier ticks.
These are hypotheses for the proof. The five-zero test never checks
them. Everything beyond the four marker bits is arbitrary.

| Offset from t | Physical observation |
| --- | --- |
| 43 through 47 | Five zeros at site 73. The first completion is at 47. |
| 44, 46, 60 | Highs at 73 are missing, all outside the accepted phase. |
| 48 and 49 | Two unexpected highs at 73. |
| 65 | The entire oscillator west of 76 has recovered. |
| 73 | First missing high at phase 71. Sites 73 and 74 read `01`. |
| 138, 203, 268 | The same pair regenerates at sites 54, 35 and 16. |
| 288, 289, 299 | Site 0 reads three highs at the alarm offsets. |

In the first 74 ticks after t the only disagreements at site 73
are precisely 44, 46, 48, 49, 60 and 73. The earlier glitches are
features of one traveling packet. They do not represent separate
attempts to transmit an independent halt bit. The recovery and
retransmission happen on one unedited Rule 30 run.

## Why one late low works

There is a separate sender-independent theorem for any column J
at any tick T ≥ 3 with `(J − 25T) mod 137 = 71`. Three ticks before T,
all sites strictly west of J must agree with the reference plate.
On the three prior ticks require the contact at J to agree only
when the plate at J−1 is zero. A one there masks the eastern input
in Rule 30. Under those conditions a low at J on tick T **forces**
site J+1 high. No additional eastern hypothesis enters.

The restored plate and these two bits generate a four-bit westbound
marker 16 sites farther west after 57 ticks. Eight more ticks give
the same two bits 19 sites farther west. This repeats indefinitely.
Even replacing the entire suffix strictly beyond the two known bits
at a checkpoint leaves the next checkpoint intact. At J=73 the
first recovered pair guarantees the site-zero triple 226 ticks
later. If site zero was undisturbed before T, that last high is its
first deviation. The geometric proof works for arbitrarily late T.

## Scope of the physical connection

For every source row, appointment and distance index, the Solo port
has exactly these alternatives. A high preserves site 73 forever.
A low supplies the arrival hypotheses above. Increasing the distance
index by one delays receipt by 8,905 ticks without any change to the
receiver. A raw low therefore gives five zeros and the later triple
even when the alarm sits arbitrarily far from the sender.

For **each** cyclic table, tape, command count k and distance index
there is a finite installation on the same fixed exteriors where the
five-zero alarm ever occurs iff the tape at k is empty. Later virtual
visits count as empty. In the eight-rule example the same test also
reads the generated daughter bit from the rank-31 installation.
The appointment can depend on the source execution. These
installations can differ with k. The conditional receiver theorem
alone cannot authenticate an arbitrary incoming signal as a halt.

## Verification

Import `Rule30.WatchHeadCanalWelcomeResult` and see
`Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Welcome`.
The main declarations are `Admit.hit`, `Hit.next`, `Hit.restore`,
`Arrival.trace`, `Arrival.first`, `Arrival.accept`, `Admit.signal`,
`Admit.first`, `Admit.anyEast`, `arbitrary`, `generated` and `four`.

```sh
make orbit_fast
python -m research watch_head_canal_welcome
python -m unittest discover -s tests -p test_watch_head_canal_welcome.py
```

The period-two replay uses the [short generated appendant fixture](../landing/README.md).
An appended one behind the old zero gives five zeros at 117953,
the rearmed contact at 117979 and the site-zero alarm at 118205.
Appending zero leaves the head alarm silent. Tests also flip
one, three and 36 cells just east of the accepted pair.
