# A moving reader on a recovered clock

[Reader.read](../../../Rule30/DoubleRelayBobbinTrackPostReader.lean) works for any
cyclic tag program whose queue never empties. The board may have a different
western preparation at each installation. Given a recovered clock for that
board and the literal starting data, the reader recovers **every head bit**
from the ordinary Rule 30 evolution.

To locate command i, keep the elapsed time and pending queue length in
[Walker](../../../Rule30/DoubleRelayBobbinTrackPostReader.lean) units. Initialize them
to zero and three times the starting word length. Use

    T = P (launch(0,w) + elapsed + skip(3i,false) + wait(clock,3i))
    A = T + tap(3i+1).

Read the raw cell at (T,A) and use that bit to advance the two counters.
The probe has no argument for the current queue or the halt status.
Both coordinates [increase strictly](../../../Rule30/DoubleRelayBobbinTrackPostReaderOrder.lean).
The dates can still disclose data. The decoder is external and it needs
the launch offset of the starting word. Agreement of two same-scale
boards from the relevant tap eastward suffices for the same appointment.

[Header](../../../Rule30/DoubleRelayBobbinTrackPostReaderHeader.lean) shifts the
literal source east by d sites. At the moving boundary the eastern suffix
returns at the original period multiplied by 2²⁴. This leaves room for a
stationary controller to supply activity on the same orbit.

## A periodic receiver and an open connection

[Duo](../../../Rule30/DoubleRelayBobbinTrackPostReaderDuo.lean) installs the
[Pendulum](../seven_pendulum/README.md) station at the
west of the literal Duo source. Its active trace gives the clock needed
above. Adding 2,097,152 ticks to each recovered date puts the desired
arrivals on the even listening turns while preserving the seven phases of
the Duo signal. The order of high pulses is preserved too.

The implication in `Duo.receiver` requires `Pendulum.Supplies`. In
particular, at every even listening turn the actual data cell has to be
high exactly when a high pulse is due. Neither this physical wire nor the
absence of stray highs has been proved. A periodic control and a valid
reader on one row by themselves do not prove a stationary halt test.

## Scheduling multiple inputs

[Jobs](../../../Rule30/DoubleRelayBobbinTrackPostReaderJobs.lean) enumerates all
two-counter programs and all initial states, including arbitrary program
counters. The pair code is

    key(x,y) = 2^x (2y+1).

Read a positive code by counting its trailing zeros and halving the
remaining odd part. Zero is the empty program. Encode an instruction list
by pairing each instruction with the encoded suffix. Pair the program
counter, X and Y successively with the table code to obtain a job number.
At round `key(k,pack(a))` the decoded job is a, for every k. This fair
schedule needs no advance bound on the number of steps.

```sh
lake build Rule30.DoubleRelayBobbinTrackPostReaderJobs Rule30.DoubleRelayBobbinTrackPostReaderDuo
```

## One shared western tape for every CM2 input

[Reader.All](../../../Rule30/DoubleRelayBobbinTrackPostReaderAll.lean) uses
[Dovetail](../post_dovetail/README.md) with the fixed
five-rule [Pulse](../../penta/tempo/README.md) program. For job a use the literal
Pulse input from site 38 eastwards. **All sites west of 38 are identical
for every job.** The far east is blank. Let R(n) be the common table of
receipt times, and put

    n = key(k,pack(a))
    value(a,k) = run(row(a),R(n),164).

For a nonterminating job all these values are zero. For a terminating
job they are all one after a finite prefix. The sample times increase
strictly with k. Keeping any unbounded subset of trials preserves
detection beyond any cutoff, including a cutoff in ordinary Rule 30
ticks. Other jobs' trials carry no guarantee on this input. Editing
only the launch cell on the assigned orbit reverses that trial's
raw reading.

This uses an infinite, provably aperiodic western tape. The table is
common because it is built for the entire enumeration. Each entry
uses a particular job. A single shared table can still carry the
results of all the different computations.

## A timing audit

[Calendar](../../../Rule30/DoubleRelayBobbinTrackPostReaderCalendar.lean)
proves something stronger than disclosure of the answer bit. Given
the stage n, the payload length m, and just the consecutive receipt
times R(n−1), R(n), one can recover **the entire current queue** with no
orbit queries. At n=0 the first date is ignored. As in
[Path](../../penta/path/README.md), the timing information alone suffices for the
same halting criterion.

1. The previous protected horizon S is zero initially. Thereafter
   it is R(n−1) + 39949 + 68144(n−1). The command number i is the
   fixed Pulse tick at slot S + 1000 + m + n. The exponent r is
   m + the encoded table length + 29 + 3i + 1. Set Q = 2^r.
2. Write T = Q q for the launch date and k for the hop count. The
   receipt time is R = T + 64360 k. The marker bound gives
   0 ≤ T−k ≤ 4Q. Therefore f = floor(R/(64361 Q)) satisfies
   f ≤ q ≤ f+4. Also q ≡ R·3^r modulo 5 because 2·3 ≡ 1 and
   64360 ≡ 0. This determines q uniquely, then T and k.
3. Subtract 70(T−k−126) from q. The result is the queue's
   base-eight body divided by two, plus 2 and a phase correction.
   Residues 2 and 3 modulo 8 identify correction 70, residues 5 and 6
   identify correction 105. Undo the two additions and double.
   Reading from the low end, digits 4 and 6 give bits 0 and 1.

[Modulo](../../../Rule30/DoubleRelayBobbinTrackPostReaderModulo.lean) and
[Receipt](../../../Rule30/DoubleRelayBobbinTrackPostReaderReceipt.lean) prove
the arithmetic and geometry. [Reconstruct](../../../Rule30/DoubleRelayBobbinTrackPostReaderReconstruct.lean)
gives an explicit decoder even with an unknown tap phase.
The result concerns these particular appointments. It does not exclude
a different signal or receiver.

### Reproduction

```sh
lake build Rule30.DoubleRelayBobbinTrackPostReaderCalendar
python -m research double_relay_bobbin_track_post_reader
python -m unittest discover -s tests -p test_double_relay_bobbin_track_post_reader.py
```

The small source has appendants 10 and 01 and period four.
At command 2 its two real moving contacts and their computed travel
times give the following decoder check.

| Initial word | Launch tick | Site | Calculated receipt | Decoded queue |
|---|---:|---:|---:|---|
| 01 | 766,976 | 766,994 | 49,353,945,776 | 01 |
| 11 | 1,543,680 | 1,543,700 | 99,343,520,640 | 1001 |

The replay checks the moving contacts using finite bands, then applies
the flight formula. It does not simulate tens of billions of ticks.
The tiny rank-zero fixture is outside the gap bound. Both the full
Dovetail geometry and the all-input claim are proved in Lean.
