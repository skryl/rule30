# A data-independent reporting clock on the five-phase queue

[Tempo.shape](../../../Rule30/PentaTempoBuild.lean) implements the
[Twin calendar](../twin/README.md) by changing the finite fifth appendant
of the [Penta table](../overview/README.md). The first four appendants stay
`10000`, `10`, `10000`, `0`. The new system keeps running forever.
At known binary command numbers its actual head bit reports whether the
simulated machine has halted. Every subsequent report repeats the
answer once the source has halted.

The compiler applies to any legal controller that emits exactly two
letters per input and has the prescribed half-width cuts. With a
fixed alphabet size, the report dates are independent of the
controller's output data, incoming carries and branch decisions.
The fifth appendant contains the controller. Its length is independent
of its contents. All input and program data are computable directly.

These dates count ordinary cyclic tag deletions. Mapping them to
visits of a Rule 30 observer still involves the Queue's physical time
and ray. The result by itself supplies no stationary Rule 30 alarm.

## One source and one calendar

[Pulse.terminates](../../../Rule30/PentaPulse.lean) instantiates this construction
with the fixed 719-label interpreter. Write F and A for its two constant
costs. In zero-based cyclic tag commands the first report is at
10F + A − 7. After a report at j, the next is at 4j + 3(A − 10F + 7).
Changing the initial program, counters or entry label changes neither
constant. Setup pads the tape so the earliest unused reports are low.

At those command numbers every nonhalting input gives all zeros.
Every halting input eventually gives ones forever. The queue never
empties, even when it is reporting halt. Any unbounded subsequence
of report numbers suffices. [Pulse.observe](../../../Rule30/PentaPulseRead.lean)
extends this equivalence to a Rule 30 orbit with the external
[head reader](../visits/README.md). The physical appointment times can
depend on the execution even though the tag commands do not.

## Balancing the raw writes

The cost of a high digit is the binary length of its appendant.
Thus a high in phase 0 costs five, one in phase 3 costs one, and so
on. Counting all births, starting with the input length, gives the
absolute tail position. The cost of a block over several sweeps is
the sum of the costs of all its successive images.
[Flow](../../../Rule30/PentaTempoFlow.lean) proves additivity across both
neighboring blocks and consecutive sweeps.

* Every [selector](../../../Rule30/PentaTempoSlot.lean) has 191 digits.
  The four sweeps with trace `0000` or `2030` cost exactly 1690
  binary births, whether the digit survives or disappears.
* Each [carry adapter](../../../Rule30/PentaTempoMove.lean) has 521 digits
  and costs 2970. The four cases preserve the carry, raise it, lower
  it or shift the trace for a broadcast.
* A [padded key](../../../Rule30/PentaTempoSeal.lean) taking phase p to q
  and emitting n digits has width 6n + 10 + q − p and cost
  10n + 10 + q − p. Its padding consists of erased groups of five
  threes. The address adapters of a frame run in opposite directions,
  cancelling the signed differences at every layer.
* Each [frame](../../../Rule30/PentaTempoFrame.lean) calls the same directory
  exactly once. First the carry and the wrap bit select a section.
  Within each section all leaves have identical widths, including
  unused addresses. The [directory](../../../Rule30/PentaTempoDirectory.lean)
  therefore costs a fixed amount per wrap class.

## Birth of the report bit

At half-width h the ordinary cycle wraps exactly h of 2h symbols.
A wrapped output pair has one extra key. Reading those keys rotates
the prefix behind the unwrapped output. Each recovered frame ends
with a digit 3. Its key therefore ends with the commands 0,3,3,
which produce the seven raw bits `1000000`.

[Wrap](../../../Rule30/PentaTempoWrap.lean) places five additional threes at
the front if the last output letter is marked, and at the back
otherwise. Each additional three appends one zero. The total cost
is unchanged. Seven places before the new tail the binary bit is
high exactly when marked. [Here.beat](../../../Rule30/PentaTempoMark.lean)
identifies this position in the actual binary FIFO. No test is
performed by the installer.

With F digits per frame and cost A per wrapped and ordinary pair,
the ordinary cycle costs Ah bits and the broadcast costs 2Ah.
The next half-width is 4h. The initial tail is 10Fh. Thus report k
has absolute zero-based binary index

```
10Fh + Ah(2·4ᵏ − 1) − 7
```

The compiler proves A ≥ 20F. The [initial padding](../../../Rule30/PentaTwinSchedule.lean)
then gives a single calendar for all input sizes.

## Exact compressed replay

```sh
python -m research penta_tempo
python -m unittest discover -s tests -p 'test_penta_tempo.py'
```

The replay compiles all 228 letters of the three-label transfer
example. It runs on concatenations and finite letter substitutions.
Each sweep evaluates all five images of an active substitution and
checks that every image returns the specified phase. This allows
sharing even when the replacement words have enormous lengths.
The code computes the report directly from the seventh binary position
back from the tail. Only after obtaining the bit does it compare with
the independent symbolic controller and check the full recovered
tape, using exact equality.

For half-width 6 and Y = 0 the first five reports are

| Start | 0 | 1 | 2 | 3 | 4 |
| --- | --- | --- | --- | --- | --- |
| X = 0 | 0 | 1 | 1 | 1 | 1 |
| X = 1 | 0 | 0 | 0 | 1 | 1 |

Both runs use exactly the same binary dates and fifth appendant.
In this instance the first date is
7290420015154931977801655906528401910034613752843177014111003.
