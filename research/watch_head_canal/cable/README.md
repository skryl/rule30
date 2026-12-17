# Cable

The sender now has its own finite encoding. It can be built before
choosing a receiver or a separation. A single unmodified sender drives
any sufficiently long receiver. Both pieces are initial Rule 30 cells.

## Construction

Use the same two [Tide](../tide/README.md) input families,
marked phase, raw header and candidate age. In the sender's local
coordinates the selected moving tap starts at site `1−2u` and reaches
`1−u` at tick `u`, where `u` is the clock period times the age.
Keep all initial Queue cells from that tap eastward.

The carrier is temporal phase 3 of the period-28
[Carrier](../../../Rule30/Carrier.lean) field. In coordinates moving one site
west per tick the carrier has period 4. Diagonal 0 is always low,
and diagonal 1 is low at every multiple of 4. Work backwards from
the required cold carrier on the half-line through site `−u` at tick
`u`. Each predecessor bit immediately west of two known bits follows
from Rule 30 by XOR. The resulting patch matches the carrier everywhere
through `−28u` at tick zero. Both ends of the finite sender interval can
be padded to depend only on input length. The eastern tail is zero.

At a positive contact the mismatch on diagonal 1 is permanent in the
standalone transmitter. At each tick the two lower bits are cold and
the nearer one is zero. Thus the leftmost argument of Rule 30 adds
the same bit to both versions of the traveling cell. This carries an
actual one-bit difference all the way west. A negative has no such
difference.

## Isolation

For a receiver with pin `p` and release tick `T`, shift the sender by
`p+T−1`. West of `p−T` use the idle receiver. The joined row has an
unchanged periodic cable between sender and receiver. On the Tide
instances `64u ≤ T`. Every site through `p+T/2` has the same history
as the idle receiver throughout all computations up to tick `T/64`.
Every site through `p` agrees at every tick before `T`. Only then
does the stationary pin read the candidate bit.

The fixed 65-cell Loom detector fires exactly once on a positive
and never on a negative. Changing only the actual first marked head
prevents every future report. Flipping the traveling bit at any
intermediate tick also reverses the outcome. Higher sites can be
changed repeatedly during transit without changing the in-flight
discrepancy. The proof uses only the Rule 30 updates through the
advancing front.

## Scope and checks

The source promise is nonregular, with arbitrary numbers of generated
commands and unbounded writing on negatives. The receiver is independent
of the input among all words of a given length. The transmitter still
uses the neutral prefix and remaining length to prepare one candidate
appointment. The active arms enter through the actual raw Queue launch
rank. This construction does not provide repeated unscheduled tests for
an arbitrary cyclic tag program.

In `Rule30.SparseTag.Tide.Fixed`, see `transmitter`, `packet`,
`standAlone`, `install` and `attach` in
[Packet](../../../Rule30/WatchHeadCanalCablePacket.lean). See `early`,
`split`, `untouched` and `released` in
[Curtain](../../../Rule30/WatchHeadCanalCableCurtain.lean), `robust` and
`reversal` in [Veto](../../../Rule30/WatchHeadCanalCableVeto.lean), and
`works`, `veto`, `continuing`, `batchAt` and `releaseContrast` in
[Result](../../../Rule30/WatchHeadCanalCableResult.lean).

Run a small literal emitter and ordinary site-by-site replay with

```sh
python -m research watch_head_canal_cable
python -m unittest discover -s tests -p 'test_watch_head_canal_cable.py'
```

The demo uses two upper words differing at one site, contact at tick
12, and an optional one-site intervention at tick 211. It checks
the cold western band through tick 384 and the discrepancy at every
tick from contact onward. The large clocks and stationary report
are proved in Lean. The small replay exercises just the transmitter.
