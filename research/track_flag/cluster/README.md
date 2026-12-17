# Retiming the physical windows into a recent interval

[Cluster.cm2 and Cluster.twinCM](../../../Rule30/TrackFlagClusterResult.lean) cover both full eight-phase interpreters. Fix a nonnegative integer m once for the observer. Write \(L(t)=\lfloor\log_2 t\rfloor\), \(L(0)=0\), and \(L^n\) for n successive applications of L.

At any ordinary tick t, a scheduled query recovers its answer from **at most the last \(L^{m+1}(t)\) raw bits on one path**. For example, m = 0 permits a logarithmic history and m = 1 permits a double-logarithmic history. The [history theorem](../../../Rule30/TrackFlagClusterHistory.lean) puts every required sample i in the interval

\[
   i\le t<i+L^{m+1}(t).
\]

The clock gives addresses and selects tick windows. Both the markers and all packet data come from physical Rule 30 cells. The external observer checks the packets. Each query requires recent samples from an archive or from a running listener. There is no intervention in the evolution.

Start observing at any ordinary tick r. After at most \(L^{m+1}(r)\) ticks, [Cluster.agrees](../../../Rule30/TrackFlagClusterListen.lean) gives exactly the uninterrupted answers. The implementation suppresses earlier reports. For every source program, starting counter state and cutoff C, a report at some tick after C is equivalent to source termination.

The price is a much slower reporting schedule. Even the first group begins at a timestamp with more than \(2^{64}\) binary digits. These estimates concern required history and observer startup, with no efficiency guarantee for generating the orbit or waiting for a report.

## Same physical orbit, later observation times

The [original sparse observer](../recall/README.md) queries one candidate rectangle in several short windows. Each epoch e carries one raw payload bit. All epochs of a delivered block have the same leading set bit. Group all positive epochs \(K\le e<2K\) for each power of two K. Epoch zero was disabled.

For fixed strobe period \(P=2^b\), define

\[
 S_K=P2^{48K},\qquad D_K=P2^{64K},\qquad
 B_K=P2^{E^m(D_K)},\qquad E(n)=2^n.
\]

The new time of an observation at old tick u in epoch e is

\[
       B_K+(e-K)S_K+u.
\]

[Cluster.enough and Cluster.multiple](../../../Rule30/TrackFlagClusterSlots.lean) show that a stride contains the entire old window, and the translation is a multiple of the required Queue period. In the frame moving one cell right per tick, this period preserves all sites east of a sufficiently deep tap. The dependency in that frame is one-sided. [Cluster.observed](../../../Rule30/TrackFlagClusterTransfer.lean) therefore transfers the raw value at each selected site to the later tick. This applies even when the first-row proposal is wrong.

The whole group fits into \(K S_K\le D_K\) ticks, and \(D_K\le L^{m+1}(B_K)\). Those two inequalities place the entire block inside the recent history interval. [Cluster.atTick](../../../Rule30/TrackFlagClusterQuery.lean) proves the new reports are precisely the old Solo reports at the translated times.

## The path

[Cluster.address](../../../Rule30/TrackFlagClusterAddress.lean) is determined by b, m and t, independently of the input and observations. Its speed is zero or one on every ordinary tick. Its moving offset never increases and eventually leaves any fixed offset behind. At all times,

\[
  -30-\lfloor 3L^{m+2}(t)/8\rfloor
        \le x(t)-t\le -30.
\]

To find the group, compute

\[
 d=\left\lfloor L\left(\left\lfloor L^{m+1}(\lfloor t/P\rfloor)/P\right\rfloor\right)/64\right\rfloor.
\]

When d = 0 the offset is −30. Otherwise \(K=2^{L(d)}\). Divide \(t-B_K\) by the power of two \(S_K\), cap the quotient at \(K-1\), and add K to get e. Use the original epoch's pause sequence at the local time \(t-B_K-(e-K)S_K\). Between groups the path coasts on the next moving ray. [Cluster.current and Cluster.tick](../../../Rule30/TrackFlagClusterClock.lean) justify the inverse calculation and boundary transitions.

For each fixed m the address calculation uses a fixed number of clock-word shifts, binary lengths, additions, subtractions, masks and comparisons. The zero-rank branch avoids constructing the first enormous timestamp. Once a group is active, its origin is already at or before t. Checking a query may still require multiple samples.

## Checks

```sh
lake build Rule30.TrackFlagClusterResult
python -m unittest discover -s tests -p test_track_flag_cluster.py -v
```

[track_flag_cluster.py](track_flag_cluster.py) supplies the address, clock, and retrospective query. The [tests](../../../tests/python/track_flag/test_track_flag_cluster.py) check dormant times, relative slot boundaries, movement, sample ages and the startup inequality. They also compare actual finite Rule 30 suffixes on a small encoded input before and after four accessible period shifts. Active group checks work relative to the common origin. No simulation up to the giant absolute timestamps is claimed.
