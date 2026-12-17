# A physical return at a rational multiple of an address

A single Rule 30 bit selects the speed of a travelling signal. The
change makes the signal cross a fixed observation path. At the first
crossing the receiving cell changes to one, is used by the cell at
the same physical site one tick later, and returns to zero on its ray
seven ticks after the write. Disabling the turn gives zeros along the
entire observation path.

Choose any integers $p>d>0$. On input address $m=dn$, the first
response is at station $pn$. A path needs only a repeating list of
steps fixed by $p,d$. Different paths can read the **same orbit**.
The turn address is encoded in the input. There is no proof here of
a computation choosing and installing successive turn addresses.

## Two speeds on one background

The stations use the [Choice](../choice/README.md) construction. Identity
routing repeats to the left, with spatial period 213,118 including
the phases of the waiting stations. The right background is blank.
Station $i$ starts on ray $-9266i$, where ray $j$ at tick $t$ means
ordinary site $j+t$. The initial marker is in slow mode.

Arming station $m$ changes only its routing card of 2,753 rays. The
other cells in the initial row are independent of the choice. The
armed card routes the command to one. Otherwise the command remains
zero. All stations after the turn retain the selected speed.

| Mode | Ticks per station | Physical displacement |
| --- | ---: | ---: |
| Slow | 7,134 | −2,132 |
| Fast | 7,088 | −2,178 |

At tick $4228+7134i$, ordinary site $-1273-2132i$ is one for every
$i<m$. At $i=m$ it is zero exactly when the turn is armed. This
first deviation is a literal selector used by the following transfer.
The turn at $m$ launches a fast signal. From then on the marker
reaches station $i>m$ at tick $7088i+46m$. On the passive orbit
the outgoing selector stays one forever.

## Receiving the return

The following rule is independent of the input. Start at tick
2,148 and site −634. Read one cell. After each reading perform
the following move.

* For the first $d-1$ moves in each block of $d$, take $k=1$.
* For the last move take $k=1+p-d$.
* Wait $7088k+46$ ticks and move $2178k-46$ sites left.

Every move lies strictly inside the light cone. A walker could move
left one site per tick for the displacement and hold for the rest.
One block has displacement $-2178p+46d$ over $7088p+46d$ ticks,
so the mean speed lies strictly between the two signal speeds.
The path is an observation convention. Only the marker and gate
dynamics have been constructed from Rule 30 cells.

Number readings from zero. The station at reading $s$ is
$i=p\lfloor s/d\rfloor+(s\bmod d)$. Its tick and site are

$$
t=2148+7088i+46s,\qquad x=-634-2178i+46s.
$$

Until its fast arrival a waiting station checks two cells on the
same rays every 46 ticks. At the active check it complements exactly
one. The path reads the lower of these two cells. At a passive turn
the slow command selects the other cell even when the reader meets
an active check. Consequently all samples are zero on that orbit.
On the armed orbit every $s<m$ gives zero, and $s=m$ gives one.
No claim about later samples is needed for first detection.

For $m\ge d$ this write occurs strictly after the outgoing deviation.
In a **separate diagnostic** replace just that outgoing bit, leaving
the rest of the row unchanged. A forced one suppresses all returns
forever, and a forced zero gives the first return at $s=m$, starting
from either seed. Lean checks even the samples made while the next
station is still waiting. The ordinary execution uses no edits.

## Replay

```sh
make orbit_fast
python3 -m research quad_echo 4 --ratio 5 2
python3 -m research quad_echo 4 --ratio 5 2 --passive
python3 -m research quad_echo 2 --ratio 5 2 --flip
python3 -m research quad_echo 3 --ratio 25 3
python3 -m unittest discover -s tests -p test_quad_echo.py
lake build Rule30.Quad.GliderEchoCausal
```

For $m=4$ and ratio $5/2$ the turn occurs at tick 32,764 and site
−9,801. The write at station 10 occurs at tick 73,212 and site
−22,230. The [replay](quad_echo.py) checks the previous and restored
values as well as the receiving site's next tick. The passive replay
is finite. The silence theorem has no deadline.

The physical speed change matters when interpreting a readout.
Even a prescribed moving wall can supply timing information to an
external counter. Here the returning pulse, its selected write and
the next local response all occur in the actual automaton.
The measurement path still chooses the numerical gain, and the
single exceptional card supplies the turn. This does not implement
an autonomous multiplier with feedback or a universal halt detector.

## Lean results

The namespace is `Rule30.Quad.Glider.Echo`.

* [Seed](../../../Rule30/Quad/GliderEchoSeed.lean) proves the fixed exteriors,
  bounded defect, command, arrival and two-speed continuation.
* [Line](../../../Rule30/Quad/GliderEchoLine.lean) proves the sampled write,
  local use, restoration, periodic path, speed and exact first return.
* [Turn](../../../Rule30/Quad/GliderEchoTurn.lean) identifies the outgoing
  deviation and the selector in the unedited orbit.
* [Wait](../../../Rule30/Quad/GliderEchoWait.lean) proves pre-contact silence
  and active transfer after a selector replacement.
* [Causal](../../../Rule30/Quad/GliderEchoCausal.lean) proves the single-site
  change, strict causal separation and both diagnostic outcomes.
