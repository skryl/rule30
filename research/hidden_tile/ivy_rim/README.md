# A clock with a live input one cell away

The stationary sensor is Rule 30 site **0**. Site **1** is its
immediate right input. All runs use one initial row and ordinary
Rule 30. The separate one-cell changes below test causality.

Write P = 194945. Every turn k starts at Pk. The underlying
[bounded queue](../ivy_fifo/README.md) reads a raw writer at
site 1630 on tick Pk + 15977 and its generated child at site
1723 on tick Pk + 16075. [Loaded.action](../../../Rule30/HiddenTileIvyRimQueue.lean)
uses that child to decide whether the current appendant enters
the next tape. After the literal installation, two fixed sites
16850 and 16853 give the whole tape at each return.

## What the sensor sees

[Loaded.gate and Loaded.safe](../../../Rule30/HiddenTileIvyRimGate.lean)
evaluate Rule 30 on the following triples in spatial order
−1, 0, 1. The table applies to tapes made of ones, including the
empty tape.

| Offset in turn | Tape | Triple | Next value at site 0 |
| --- | --- | --- | --- |
| 24459 | empty | 001 | 1 |
| 24459 | 1 or 11 | 000 | 0 |
| 24520, 24522, 24524 | 1 | 010 | 1 |
| 24520, 24522, 24524 | 11 | 011 | 1 |

The two nonempty cases give **the same complete trace** at site
0 for the whole turn. Their first disagreement at site 1 is
on tick 24520. At each of the three contacts site 0 is high.
Rule 30 therefore masks the right input to that update. At the
empty test both lower cells are zero and the sensor copies the
right input.

For a fixed periodic control table the reference trace repeats
every P times the table size. [Break](../../../Rule30/HiddenTileIvyRimClock.lean)
asserts equality with it at every earlier tick and a discrepancy
exactly on tick Pk + 24460 for the first empty turn k.
[FirstLoss](../../../Rule30/HiddenTileIvyRimClock.lean) compares the run
directly with its own previous period when one is available.

## The same initial equipment for both outcomes

[Reserve.experiment](../../../Rule30/HiddenTileIvyRimResult.lean) uses n
copies of the rule 1, followed by ε and 11. Each program admits
one finite-patch encoding between periodic exteriors. Only sites
16846 and 16847 vary across the four represented inputs. The
pairs 00, 01, 10, 11 stand respectively for the empty tape,
01, 1, 11. The full queue theorem covers all four. The empty
test as stated above uses the unary domain. On tape 01 the
first zero also gives a low writer.

* The empty tape breaks at tick 24460.
* Tape 1 exhausts after n+1 turns. Its first deviation from
  the 11 run is at P(n+1) + 24460.
* Tape 11 keeps the clock forever. Each traversal contains
  a deletion from 11 to 1 followed by a live double write
  restoring 11. The reserve at the neighboring site changes
  twice every traversal, including on the fixed two-rule
  program with n = 0.

## A physical change that passes the current clock test

Use any turn k of the 11 run with a = k modulo (n+2) at most n.
Change **only site 1** on tick Pk + 24520. The current clock
beat survives in full. After this turn the tape has a single
one for n−a further turns. Then it is empty forever.
[Reserve.switched](../../../Rule30/HiddenTileIvyRimReserve.lean) proves
all those subsequent raw launches and the first deviation at

    P(k + 1 + n − a) + 24460.

[Reserve.replayLoss](../../../Rule30/HiddenTileIvyRimResult.lean) gives
the corresponding first failure of a comparison with the previous
period. During any copy, a separate flip at the writer or generated
child produces **the same future tapes** as the neighbor change,
but already changes the current sample at Pk + 24460.
[Reserve.agreement](../../../Rule30/HiddenTileIvyRimVeto.lean) proves both
the difference and the agreement.

The single-neighbor edit puts the moving signal in the other
high lane after nine ticks. [RimSwitch](../../../Rule30/HiddenTileIvyRimSwitch.lean)
certifies the local calculation, [RimReturn](../../../Rule30/HiddenTileIvyRimReturn.lean)
recovers the full western control row and new contact, and
[RimShadow](../../../Rule30/HiddenTileIvyRimShadow.lean) checks the
stationary trace throughout this change.

## An autonomous break after alternating contacts

[Wrap.experiment](../../../Rule30/HiddenTileIvyRimWrap.lean) instead uses
m pairs ε, 11 followed by one more ε. On input 11 there are
2m+2 successive nonempty turns. The reserve at site 1 alternates
at every turn. The final deletion and the next deletion across
the table wrap exhaust the queue. Write L = P(2m+1). The first
failure against the run's own L-tick past occurs exactly at

    P(2m+2) + 24460.

All earlier comparisons from tick L succeed. This experiment
uses no intervention. Increasing m increases the program size.
The physical queue in both families holds at most two symbols.
