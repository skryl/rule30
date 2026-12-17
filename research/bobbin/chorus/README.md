# One stationary word detects changes to many pending writes

In this five-rule experiment the original orbit stays silent. A
diagnostic change to a pending high can change a later head read
and produce a first report. The detector looks at eight consecutive
sites, −11 through −4, on every row.

- [Thirteen words](../../../Rule30/BobbinChorusSignal.lean) cover
  thirteen phases. The [all-time comparison](../../../Rule30/BobbinChorusAlarm.lean)
  rules out every word on the intact preparation, including startup.
- [Common phase](../../../Rule30/BobbinChorusClass.lean) proves the
  existence of one detector and one sampling phase shared by arbitrarily
  many distinct pending highs on suitable installations. The number of
  highs is unbounded across preparations. Installation delay grows with
  the requested capacity.
- [Origins and later reads](../../../Rule30/BobbinChorusOrigin.lean)
  locate the source highs. The [intervention proof](../../../Rule30/BobbinChorusImpact.lean)
  follows a change to the affected head while earlier scheduled reads
  agree. [Raw updates](../../../Rule30/BobbinChorusRead.lean) connect
  these cells to the physical gates in the [degree study](../parity/README.md).

The common word is obtained by a finite partition argument. This is
a sensitivity result. The test still needs an actual stopping event
to create the change, and the queue interpretation still uses scheduled
samples.

```sh
lake build Rule30.BobbinChorusRead
```
