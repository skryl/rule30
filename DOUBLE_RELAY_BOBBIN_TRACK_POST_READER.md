# A moving reader on a recovered clock

[Reader.read](Rule30/DoubleRelayBobbinTrackPostReader.lean) works for any
cyclic tag program whose queue never empties. The board may have a different
western preparation at each installation. Given a recovered clock for that
board and the literal starting data, the reader recovers **every head bit**
from the ordinary Rule 30 evolution.

To locate command i, keep the elapsed time and pending queue length in
[Walker](Rule30/DoubleRelayBobbinTrackPostReader.lean) units. Initialize them
to zero and three times the starting word length. Use

    T = P (launch(0,w) + elapsed + skip(3i,false) + wait(clock,3i))
    A = T + tap(3i+1).

Read the raw cell at (T,A) and use that bit to advance the two counters.
The probe has no argument for the current queue or the halt status.
Both coordinates [increase strictly](Rule30/DoubleRelayBobbinTrackPostReaderOrder.lean).
The dates can still disclose data. The decoder is external and it needs
the launch offset of the starting word. Agreement of two same-scale
boards from the relevant tap eastward suffices for the same appointment.

[Header](Rule30/DoubleRelayBobbinTrackPostReaderHeader.lean) shifts the
literal source east by d sites. At the moving boundary the eastern suffix
returns at the original period multiplied by 2²⁴. This leaves room for a
stationary controller to supply activity on the same orbit.

## A periodic receiver and an open connection

[Duo](Rule30/DoubleRelayBobbinTrackPostReaderDuo.lean) installs the
[Pendulum](DOUBLE_RELAY_BOBBIN_TRACK_SEVEN_PENDULUM.md) station at the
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

[Jobs](Rule30/DoubleRelayBobbinTrackPostReaderJobs.lean) enumerates all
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
