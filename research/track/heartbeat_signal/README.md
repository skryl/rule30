# A raw stationary level cannot carry the Latch clock

[Return times](../../../Rule30/TrackHeartbeatPulse.lean) ·
[Rate bound](../../../Rule30/TrackHeartbeatRate.lean) ·
[Separation](../../../Rule30/TrackHeartbeatSparse.lean) ·
[Application to both clocks](../../../Rule30/TrackHeartbeatSignal.lean)

Take a Rule 30 row with a leftmost black cell and choose any fixed
site. Suppose every high there must lie within W ticks of a real
[Latch](../../double_relay_bobbin_track/latch/README.md) launch, starting at
any arming time. This fails for **every** finite W. It also fails
with lows, with Walker read times, or with any subset of the desired
pulses. Even on a single run, both levels have arbitrarily late
occurrences outside all the allowed windows.

The starting row need have no relation to the Latch clock. In
particular, changing the finite input header to avoid shared orbits
does not evade this restriction. An arbitrary eastern tail is allowed.
A recognizer of a longer pattern, a receiver in an indefinitely
active western background, and a sender using different timing
remain separate possibilities.

## Why both levels have to return

Write z for the initial leftmost black cell and i for the site.
Take a start tick s with z < i+s. Define

    L(i,s) = 2s + max(0,i+2−z).

Sites i and i+1 cannot both remain constant from s through L(i,s).
If they did, the adjacent-pair traces starting at s and s+1 would
agree long enough to [reconstruct](../../../Rule30/Center.lean) the cell
at z−(s+1) at both starts. This is false at s and true at s+1.

* If site i stays high, its western neighbor must stay low on
  all but the last tick. Therefore a low appears at i by
  L(i−1,s)+1.
* While i stays low, its eastern neighbor can only change from
  low to high. It must be high at some t ≤ L(i,s), or we have a
  constant pair. The pair would then remain low/high until i changes.
  Consequently i goes high by L(i,L(i,s)).

Thus either prescribed level occurs by 4s+C for a constant C that
depends only on the initial edge and the site.

## Why missed pulses cannot help

Let f(j) be nondecreasing integer dates. Suppose every occurrence
of the chosen level after arming belongs to at least one radius-W
window. Start a new search after f(j)+W and after the edge passes.
The next hit must be attributed to a later index. The return bound
then forces f(j+1) ≤ 4f(j)+C′ with fixed C′. By induction f(j) ≤ K·4^j
for one constant K. There was no requirement to hit even one
particular window.

This contradicts 8^j ≤ D·f(j+1) for any fixed D. For both the
launch stream and the read stream, the
[gap formula](../../../Rule30/DoubleRelayBobbinTrackLatchOrder.lean)
gives at least 8^j ticks from command j to j+1, including on the
persistent forty-command terminal cycle. `signal` applies to every
`Emitter`, including the Fixed and Script interpreters. A constant
shift or bounded error can be absorbed into W.

Separately, [four more common-orbit families](../../../Rule30/TrackHeartbeatLatch.lean)
give unbounded live controls for the [periodic silence theorem](../heartbeat/README.md).
They use the Fixed or Script Latch compiler with Queue or Quiet.
The sparse-clock argument above does not require these shared seeds.

## Reproduction

```sh
lake build Rule30.TrackHeartbeatSignal
python3 -m research track_heartbeat_signal
python3 -m unittest discover -s tests -p test_track_heartbeat_signal.py
```

The finite checks compare individual raw hits against scalar cones
and use a small synthetic clock. Lean proves the unbounded statements.
