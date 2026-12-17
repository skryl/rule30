# A single late decision can depend on a long record

Fix one [three-input program](README.md), all five argument cells and an integer $k\geq 0$. Put

$$
N=2^{k+6}-39,\qquad T=2^{k+7}-1=77+2N.
$$

Use the remaining literal tape for a record $x$ of $N$ data bits and a separate switch word $s$. Start at site $-75$ and continue westward with toggles

$$
s_0,x_0,s_1,x_1,\ldots,s_{N-1},x_{N-1},s_N .
$$

Set $s_0=0$ and leave the background unchanged beyond this block. The three original outputs at ticks 71, 73 and 75 are unaffected. At tick $T$, read **the OR of sites 2 and 3**. This bit determines whether the register at site 1 affects the same site two ticks later.

For any two different records there is a **common** switch word that gives different decisions. A predictor receiving the data first and the switches separately must therefore retain at least $2^N$ distinct summaries of the data. The bound holds even when the predictor already knows the clock, the whole starting program and the five original input bits.

| $k$ | Data bits | Tick of the test | Write controlled |
| --- | --- | --- | --- |
| 0 | 25 | 127 | 129 |
| 1 | 89 | 255 | 257 |
| 2 | 217 | 511 | 513 |

## Why the test works

First consider site 3 on its own. A [previous mixed-difference calculation](../grid_memory/README.md) says that if the records first differ at $i$, common switch settings after that position can make site 3 differ. The special date is one less than a power of two. Every entry of that row of Pascal's triangle is odd, giving the required nonzero parity across the switch settings. The [layout calculation](../../../Rule30/GridFeedbackRead.lean) treats the fixed program and argument positions as 33 prior pairs of digits. The switch search leaves all of those positions untouched.

If sites 2 and 3 already give different OR values on the two records, the test is finished. Otherwise flip only $s_N$ in both runs. Its first possible effect at $T$ is site 2, which it reverses without changing site 3. This reverses the OR precisely in the run where site 3 was low. The decisions now differ.

The [capacity theorem](../../../Rule30/GridFeedbackCapacity.lean) follows because identical summaries would force the same prediction on every common switch setting. The [replay](grid_feedback.py) measures the decision directly and the [tests](../../../tests/python/general/test_grid_feedback.py) include records of lengths 25 and 89.

This is an information bound with the switches **interleaved** between data bits. It does not guarantee a single switch word that identifies all records, or an address that can retrieve any selected bit on demand. Each comparison uses two unedited initial rows. Once installed, each orbit runs without any external supply of instructions.
