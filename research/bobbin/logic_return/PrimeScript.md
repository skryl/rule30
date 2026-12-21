# A finite instruction stream can change the selected address

The [address gate](PrimeFork.md) supports arbitrary finite instruction
lists. Every packet uses the current physical selector and issues a
gate at the selected address. After the last packet the unbounded
hierarchy resumes with the final gate result stored in its second
protected digit.

## One instruction

The input has one Boolean formula and an independent bit $U$. Each
instruction specifies two arbitrary binary functions $g,h$. With
current selector $C$, set

$$ B=g(U,C),\qquad D=h(U,B),\qquad J=\begin{cases}
115& B=1,\\
121& B=0.
\end{cases} $$

As before, address $j$ at tick $t$ denotes physical position $j-t$.
If $s$ is the entry tick of an instruction, the
[execution theorem](../../../Rule30/BobbinLogicTailPrimeEpochForkMachine.lean)
and [effect theorem](../../../Rule30/BobbinLogicTailPrimeEpochForkEffect.lean)
give the following cells.

| Tick | Address | Value |
|---|---|---|
| $s$ | 65 | $C$ |
| $s+156$ | 65, 115, 121 | $B$, $B\land D$, $D$ |
| $s+156$ | $J$ | $D$ |
| $s+157$ | $J+2$ | $\neg D$ |
| $s+158$ | $J+3$ | $D\land\neg X_{s+157}(J+3)$ |
| $s+168$ | 65, 115, 121 | $B$, $B\land D$, $D$ |

Thus $D$ drives a neighboring clear or complement before the
instruction finishes. The bit $B$ physically enters the next
instruction as its selector. The later packet may overwrite $D$.
The theorem allows arbitrary lists of the $16\times16$ instruction
types with one shared independent bit $U$.

## How the command stream is prepared

The formula is evaluated by the five-state machine. At its fixed
contact time $T=48M+424$, address 65 contains the computed result.
The first instruction starts at $T$. No subsequent edits occur.

The first tick of a packet uses the two western neighbors of 65.
Their bits are $\neg g(U,1)$ and $[g(U,0)=g(U,1)]$. The ordinary
local rule thus updates the current selector to $B$. Five hold
ticks follow. The next 162 pairs are the history of the
[phase program](../../../Rule30/BobbinLogicTailPrimeEpochForkCode.lean)
for $h(U,0),h(U,1)$. They are independent of the live selector.
Only the two neighboring rays need to match this history to induce
the same eastern evolution. The masked gate tolerates any old
receiver contents.

A [single inverse](../../../Rule30/BobbinLogicTailPrimeEpochForkTrace.lean)
prepares the concatenated command list and restores the desired
western prefix at completion. Initialization uses constants,
positive formula pins and unary functions of $U$. In particular,
the compiler uses no value of the evolving selector, compares no
output, and evaluates no formula. The last statement concerns the
physical setup. The independent tests evaluate a reference program
after the run.

## A small run

Write an instruction as two hexadecimal digits. Bit $u+2c$ of a
digit gives its value on $(u,c)$. With $U=1$, the formula `x` set
to one and program `c7 36 6e 79`, the full AVX-512 replay gives

| Tick of issue | Input $C$ | Updated $B$ | Written $D$ | $J$ |
|---:|---:|---:|---:|---:|
| 145924 | 1 | 1 | 0 | 115 |
| 146092 | 1 | 0 | 1 | 121 |
| 146260 | 0 | 1 | 1 | 115 |
| 146428 | 1 | 0 | 0 | 121 |

At tick 146440 the script finishes. The permanently protected
addresses now start at 9, 121, 1706. The selected second digit
complements every six ticks. Its raw phase at completion is zero.

## Bounds and limitations

For $n$ instructions the end time is $E=T+168n$.
[Finishing the script](../../../Rule30/BobbinLogicTailPrimeEpochForkFinish.lean)
restores the western carrier of period 36, with phase two at
initialization below $-36E$. The eastern exterior is blank. Each
additional instruction adds at most 6048 sites to this bound.
The lower prefix is deliberately changing during the program.
The permanent hierarchy theorem applies after the final boundary.

The program is finite and its instruction order is chosen in advance.
The selector carries one bit from packet to packet. The adjacent gate
that consumes $D$ does not send it back to the selector. The register
readouts are external and give no intrinsic halt signal.

~~~sh
make orbit_fast preload_fast
python -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_script --program c7 36 6e 79 --full
RULE30_PRIME_FORK=1 python -m unittest tests/python/bobbin/test_bobbin_logic_return_tail_prime_epoch_script.py
lake build Rule30.BobbinLogicTailPrimeEpochForkFinish
~~~
