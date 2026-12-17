# Which signals could identify a halt?

The [three-entry queue](../ring/README.md) gives a raw mark on the moving
line at site `t+119`. The mark is exact **at instruction boundaries**.
An external observer identifies the boundaries. Taking it away does
not change one cell of the evolution. It does remove the distinction
between a genuine mark and an unrelated pulse.

At tick 4,704, site 4,823 is one on **both** of these ordinary runs.

| Input | First three launches | Does the pilot mark? |
| --- | --- | --- |
| [000](https://rule30.computer/#circuits?demo=growth&mode=tagmark&word=000&t=4704) | 0, 96, 1,632 | No. Tick 4,704 is between instructions. |
| [001](https://rule30.computer/#circuits?demo=growth&mode=tagmark&word=001&t=4704) | 0, 96, 4,704 | Yes. The third head is one. |

There are two different restrictions on any proposed simplification.
Both concern **this particular encoding and pilot program**.

## A moving strip with unlimited history

For each natural d, prefix both inputs with 3d zeros. The numbers of
leading zeros before the final bit are equal. Those zeros consume whole
cycles of three instructions, so the last bit still decides the mark.

[Window.indistinguishable](../../../Rule30/CompassRingWindow.lean) proves that
at every time t, all cells at or to the right of

```
t − (12d + 9)
```

are identical on these two runs. This includes an entire half-line.
For d = 0 even the history of all sites from t−9 rightward cannot tell
the two examples apart. For any proposed fixed width, take d large
enough. [Window.noReader](../../../Rule30/CompassRingWindow.lean) excludes any
test of the complete infinite time series in that region. The test may
use the time and remember every sample. It receives no separate input.

The proof has two parts.

1. The increasing rays of the [clock](../../watch_head/pilot/README.md) return
   after 26 ticks from ray zero rightward. Adding one ray on the
   left can at most double the period. If the extra bit changes,
   left permutivity makes it change again on the next identical
   cycle of its right neighbors.
2. The two starting phases for 001 and 000 differ by 416 strobes,
   or 13,312 ordinary ticks. Prefixing three zeros multiplies this
   difference by 4,096. The phase gap is therefore exactly
   `26 × 2^(12d+9)`. It is a return time for the whole indicated
   half-line. The moving update uses only its own ray and rays to
   its right, so the agreement persists.

## A signal anywhere in space and time

Cook's [Rule 110 compiler, §1](https://arxiv.org/pdf/0906.3248#page=1)
gives a spatial word and a temporal word that occur exactly on halting
runs. One could look for a similar pattern anywhere, at any time.

[Window.noPattern](../../../Rule30/CompassRingWindow.lean) rules that out here,
even for a predicate of the entire future seen from any chosen
space-time origin. The moving trajectory from the empty input
contains the entire moving future of input 001. In physical
coordinates that future is translated in space and time. Any
occurrence on 001 also occurs on the empty input, which never marks.

A detector confined to a **fixed absolute site** faces neither of
these two objections. In moving coordinates that site reaches
arbitrarily far to the left. In the second argument translating the
pattern would change its required location. The results also leave
other initial encodings open.

## Replay

```sh
lake build Rule30.CompassRingWindow
python3 -m unittest discover -s tests -p 'test_compass_ring_window.py'
```
