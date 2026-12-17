# A full comparison controls a fifth growing amount

A single ordinary Rule 30 orbit now combines the four amounts in
[Scale](../scale/README.md) with the recurring [address and timing
circuit](../../quad/choice/README.md). The full comparison of two updated amounts
sets the rate of a fifth register. At arbitrarily late synchronized
observations, all five can be decoded from **one configuration**. A
literal cell gives the fifth register's zero test.

There is an important restriction. The two compared amounts grow by
the same amount between observations. Their difference stays fixed,
so the comparison is carried forward after its first computation.
This does not establish a controller that can repeatedly change that
difference or reprogram its own future comparisons. Universality is
still open.

## One orbit

Take nonnegative U, V with `V//2 ≤ (U+1)//2`, and use the armed
setting `k = 1`. As in Scale, the first command increments U, keeping V.
The next command uses their new parities to select A or B for
increment. The newly written pair sends a NOR into a comparison of two
distances. Write `q = [U+1 = V]` for the full result. Inputs can agree
in all four initial parities yet send opposite results.

Let `T = 3543 + 2048*(V//2)`. The following locations are ordinary
physical sites, including their motion.

| Tick | Site | Value |
| --- | --- | --- |
| T | 0 | NOT q |
| T+10 | −7 through −4 | 1 q q 0 |
| T+11 | −7, −6 | 0, NOT q |
| T+13 | −8, −7 | q, 1 |
| T+2485 | −776 | q on the restored lookup marker |

Any finite list of two-bit routing instructions can start here. The
four upper amounts and the extra payload remain readable at every
736-tick visit. Below the list, the same periodic instruction stream
runs forever. Its stations contain a routing instruction, a pair of
memory cells and a transfer circuit. Each transfer uses the result of
the preceding write to determine both its outgoing address and its
duration. See [the timing circuit](../../quad/choice/README.md) for the station law.

The installed lower computation is common to both outcomes at T.
The inverse through the next eleven ticks uses only the same
17-bit prefix on either branch. Above it, the encoder uses the upper
seam up to tick T−1. It never takes q as input. The left outward word
has period 639,354 and the right word has period 372. A 25-cell
inverse synchronization proof ensures that the remaining input is a
finite patch. These periods are fixed across all input sizes.

## A recurring write with an unbounded wait

Use the empty finite instruction list. The repeating instructions are
negation, identity and negation. The circuit returns to the same
selector q every three instructions. A triple takes 21,310 ticks for
q=0 or 21,356 ticks for q=1.

For any positive m set

```text
t = 8176 + 2048*(V//2) + 21310*m
j = −1415 − 6488*m
D = m if q=1, otherwise 0
```

Observe the same two right-moving rays at intervals of 46 ticks. The
sites at tick t are j−12 and j. At tick t+46i their sites are j−12+46i
and j+46i.

| Observation | Lower ray | Upper ray |
| --- | --- | --- |
| Each i below D | 1 | 0 |
| i = D when q=0 | 1 | 1 |
| i = D when q=1 | 0 | 0 |

The first deviation from 10 occurs at i=D. At that observation the
next tick gives a 1 at the selected physical site. Seven ticks after
the sample, the two rays are back to 10. The same restoration holds
at each earlier wait. At tick t itself site j is exactly `[D = 0]`.
The pair is reused during a wait. Successive triples use new pairs.

## Reading all five values together

The synchronized observations have

```text
m = (392 + 1792*(V//2)) mod 2944 + 2944*n
t = 5888*l + 736
```

for n starting at zero and a corresponding nonnegative l. The first
formula always gives positive m. The time step between observations
is exactly 62,736,640 ticks on every input.

At this tick the four upper registers are at visit `8*l+1`. The
rightmost port, together with the original U and V marks, determines
m directly from the row. The decoder finds the first deviation of
the lower pair from 10 by simulating at most `46*m` ticks in its
finite light cone. The index of that deviation is the fifth amount.
The bound for this local read is computed from the row. Execution
continues indefinitely.

At each such observation the current upper values are
`U+1+4*l` and `V+4*l`. Between observations A and B gain 21,310 and
63,930 in the order set by their control mode. U and V each gain
42,620. The fifth amount gains 2,944 if the current U and V agree and
zero otherwise. This is a restricted conditional update. The fifth
amount is a timing difference. Its initial value is constrained by
the comparison.

## Replays and diagnostics

```sh
python3 -m research watch_head_feed 3 4 --stations 6
python3 -m research watch_head_feed 3 2 --stations 6
python3 -m research watch_head_feed 15 16 --snapshot
python3 -m research watch_head_feed 15 16 --snapshot --flip gate
python3 -m unittest discover -s tests -p 'test_watch_head_feed.py'
```

The snapshot option runs to the first synchronized observation. Use
the native runners for this. Other inputs can require many millions
of ticks. The two snapshot commands above both sample tick 195,040.

| Orbit | A | B | Current U | Current V | Fifth | Site −53,319 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Ordinary | 199 | 66 | 148 | 148 | 8 | 0 |
| Flip site 0 at tick 19,927 | 199 | 66 | 148 | 148 | 0 | 1 |

The second row is a diagnostic intervention. The ordinary computation
uses no edits. Lean proves that changing just the comparison cell can
select either delay with all four upper amounts unchanged at every
synchronized observation. Separate interventions at the earlier A,B
write or the later pair of result bits test their influence on the
new marker.

## Formal results

The top-level import is
[WatchHeadFeedRepeat](../../../Rule30/WatchHeadFeedRepeat.lean). All names are
in `Rule30.HeadFeed`.

| Claim | Main results |
| --- | --- |
| Common outlet and causal checks | `Wall.route`, `Wall.redirect`, `response`, `divert` |
| Updated upper amounts drive a literal selector | `read`, `selector`, `retained`, `amounts` |
| Infinite routing and recurring writes | `decision`, `progress`, `visit`, `operate` |
| Fixed outward backgrounds | `synchronize`, `backward`, `tails`, `left_period`, `right_period` |
| Exact lower observations and completion | `observe`, `Window.decode`, `Window.now`, `Window.write` |
| Joint decode, simultaneous visits and step law | `Capture.live`, `recurring`, `counterfactual`, `update` |
