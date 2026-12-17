# A stationary origin for the persistent latch

[Mirror](../mirror/README.md) exhibits a nonhalting
input whose moving rows contain an exact copy of a positive trajectory.
Every raw terminal test in that copy succeeds. Two fixed laboratory
sites can tell those trajectories apart if the installation is aligned
by its western edge.

* A single bit of memory at site 0 identifies the exact start of
  the original [Queue](../../compass_queue/overview/README.md) execution, without a clock.
* Between any two occurrences of the same proposed Queue word,
  sites 0 and 1 suffice to recover the initial tape, current ordinal
  and elapsed time. Neither occurrence has to be a real command.
* On the [eight-phase latch](../latch/README.md),
  after the first verified terminal cycle, every later cycle supplies
  such a recording. Even the proposed word can be omitted.

Only the start detector is a finite-state device. The checksum uses
a growing recording and an external inverse calculation. The two
snapshot boundaries are given. Finding those boundaries on the
orbit without a controller remains open. The checksum identifies
the actual input behind an occurrence. It does not decide whether
the occurrence is an authentic command on that input.

## One stationary start

For a fixed table p, write P for the panel period. For word w let B(w)
be its Queue body, using octal digits 4 for zero and 6 for one, least
significant first. Set

```
T = P · (B(w) + 1) + 1.
```

The [raw encoding](../../../Rule30/DoubleRelayBobbinTrackOriginCode.lean)
is one finite header patch on blank tails. Its first site is T.
The patch bits depend only on p. All input data is in its distance
from the laboratory origin. The distance can be exponential in the
tape length.

Site 0 first reads one at tick T. At that very tick the whole
original Queue input board has formed, translated east by 2T sites.
The leftmost one is at 0. Starting from a partially prepared board
also works. The [first-high latch](../../../Rule30/DoubleRelayBobbinTrackOriginStart.lean)
retains just whether it has already seen a high. It is initialized
before that edge arrives. A reset later on is not covered.

[Edges](../../../Rule30/DoubleRelayBobbinTrackOriginEdges.lean) distinguishes
different raw inputs at any two ticks in any common moving frame.
After normalizing the two time origins independently to their first
highs, an exact whole-row alias would have to drift west one site
per tick. This excludes identical whole rows in either the laboratory
or the usual east-moving frame. These statements require whole rows.

## A fresh recording at an unknown date

Let s be the unknown number of ticks since the stationary start.
At that instant the westernmost one is at −s. Read

```
(site 0, site 0 OR site 1)
```

on every tick. When site 0 is high the other cell need not be read.
The identity

```
west(t) = center(t+1) XOR (center(t) OR east(t))
```

first reconstructs the column at −1 and then each column farther
west, losing one tick per step. From L readings it recovers the
initial bits from 0 through −(L−1). When L>s, the distance to the
farthest recovered one is exactly s. [Trace](../../../Rule30/DoubleRelayBobbinTrackOriginTrace.lean)
proves this and the finite observation bound.

Suppose the first proposed snapshot has word v and ordinal n. This
means the exact moving Queue installation at address 3n, with no
claim that the command history actually reaches it. Then

```
T + s = P · 8^n · (B(v) + 1) + 1.
```

Another snapshot of the same word at any later ordinal is strictly
more than 7s ticks later, so even the first seventh of the interval,
rounded up, suffices. No absolute timestamp is needed.

For h=s/P, read the low octal digits up to the first even digit.
There are exactly n odd digits. A 3 recovers an initial zero, a 1
recovers an initial one, and a 7 means the original tape has run
out. This follows by removing one octal digit at a time from

```
h + B(w) + 1 = 8^n · (B(v) + 1).
```

[Rank](../../../Rule30/DoubleRelayBobbinTrackOriginRank.lean) recovers the
first n initial symbols. [Checksum](../../../Rule30/DoubleRelayBobbinTrackOriginChecksum.lean)
uses v to recover all of w even when n is small.

## Repeated terminal contacts

[Fixed.returns](../../../Rule30/DoubleRelayBobbinTrackOriginLatch.lean)
applies to every halting two-counter instance of the fixed eight-rule
interpreter. The marker queue has length eight. Therefore at most
eight original symbols can remain at its first appearance. By the
second appearance forty commands later the low octal digits suffice
for the entire original tape. The checksum needs only the fixed panel
period and the cut recording.

[Origin.separation](../../../Rule30/DoubleRelayBobbinTrackOrigin.lean) applies
the same readout to Mirror's copied appearances. Starting from the
second appearance, the two recordings identify their respective
opposite inputs. At least one of the stationary readings differs
before one seventh of the following interval elapses. The ordinary
moving nine-sample checks still all agree.

## Reproduce

```sh
lake build Rule30.DoubleRelayBobbinTrackOrigin
python3 -m research double_relay_bobbin_track_origin
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_origin.py
```

The replay evolves small raw Rule 30 seeds directly and cuts the
recordings at calculated test boundaries. With one empty appendant
and input 0, the spurious word 1 appears at rank zero 64 ticks after
release. The 224-reading checksum returns the actual initial 0.
For input 00 the genuine empty snapshot at ordinal two starts 864
ticks after release. The 2,048-reading checksum recovers both zeros.
