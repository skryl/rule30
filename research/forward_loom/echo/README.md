# Resume listening after the empty tape alarm

Start watching absolute sites 1 and 2 at **any** ordinary tick.
Keep the last eleven pairs. Report when either cell differs from
its value eleven ticks earlier.

* When started at tick zero, this test gives its first report on
  exactly the original [missing high](../../compass_queue/flare_column/README.md)
  at site 2.
* On a positive, the test reports again after every restart, however
  late. The pair never settles to **any** positive period.
* On a negative the two cells keep exact time forever. Their
  respective words on the standard installation are `10001000001`
  and `01111011111`.

This holds on every armed Flare receiver. In [Spark](../spark/README.md)
and [Spool](../spool/README.md) a report after any restart is
equivalent to genuine tape exhaustion under the respective promises.
The single-cell veto at the Spool empty tap restores both periodic
columns over the entire edited history.

Import `Rule30.ForwardLoomEchoVeto` and use namespace
`Rule30.ForwardLoom.Echo`. Results include `synchronous`, `restart`,
`criterion`, `spark`, `spool`, `date`, `permanent` and `veto`.

## Why the disruption persists

Let L be the start of the first 00 at site 2. The original first
missing beat is at L+1. Translating the Flare receiver shows that
every site 2−13m has its first 00 starting at L+26m. The western
boundary keeps moving. See `stations`.

Two consecutive observations of a pair give the preceding cell
on the left at the earlier time. Indeed its bit is the next
left member XOR the OR of the two current members. Inductively,
agreement for d+1 ticks forces agreement d cells farther west at
the starting tick. See `western`.

Compare records starting at t and u with t < u. Choose m so
that L+26m is at least u. After another L+26m−u ticks the newer
record reaches the translated first 00 and the older one has
yet to do so. Equal records at the stationary pair long enough
to determine these two western samples would be contradictory.
This reasoning needs no assumption on cells behind the wave.

For u ≥ L choose the first such m. At sites 1 and 2 a difference
occurs after some k further ticks with

    2k ≤ u−L+77.

Take u=t+11 for the detector. The bound depends on the elapsed
time since onset. The detector never needs to know L.
See `gap`, `bound` and `separate`.

One can choose m farther west to handle **every** adjacent pair
of absolute sites. Every positive has distinct future histories
at any two different times for each such pair. If both cells
individually had eventual periods, their product would be an
eventual period of the pair. Thus at least one cell of **each**
pair fails every eventual period. See `never`, `single` and
`recurrent`.

The single original cell at site 2 suffices for the **first**
loss. Repeated detection here uses both sites. The result leaves
open which individual cells remain aperiodic and inherits the
known candidate horizon in the Queue installations.
