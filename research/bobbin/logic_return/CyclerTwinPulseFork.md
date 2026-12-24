# One data bank shared by two continuations

The two histories from [Pulse transfer](../../../Rule30/BobbinLogicReturnCyclerTwinPulseTransfer.lean)
can choose an arbitrary continuation while retaining a common, independently
sized unary count. At sweep eight the result is an ordinary
[Reload frame](CyclerTwinPulseReload.md), so the count can direct the next
choice. This is a result for the original five-appendant cyclic tag source.

## What changes at the input

Choose two words of high labels $v_0,v_1$, a natural number $k$, and
a bit $b$. The literal binary queue has four consecutive parts.

| Part | Depends on |
| --- | --- |
| Left bank | $v_0$ |
| Right bank | $v_1$ |
| Common data bank | $k$ |
| `0000b0000b0` | $b$ |

The two bit settings give equal initial lengths and differ at exactly two
positions. Each increment of $k$ extends the common bank by 1,370 bits.
This bank is a prefix of a single periodic word with period 6,850 bits. No
bit of either program bank needs to change when the count changes.

The source consumes its normal queue throughout. A sweep consumes as many
bits as there were in the queue at its start. At sweep seven the rear cursor
is 1 or 3 according to the bit. The unselected bank and the trigger have
disappeared. The common bank has the same high labels in both runs.

## Recovering the count

The selected bank restores its word $v_b$ and leaves the rear at 1 during
sweep eight. Each common link enters at a known phase $q$ and consists of
six shifts with four labels 1 inserted when the rear equals 1. Those four
labels emit four labels 3. Six shifts advance the rear by one modulo five.
The output after sweep eight is therefore

$$
  ((1+k)\bmod 5,\;v_b\,3^{4k})
$$

The train of $4k$
labels stores the full count. For a Reload gate it restores the required cursor on the next sweep.

For example, install a Reload gate with pair $X_i$ and continuation
$W_i$ in each bank. For $k\equiv0,3\pmod5$, let $a=0,1$
respectively. At sweep thirteen the state holds $W_b$ and the count
$X_b(a)$, again in the same frame format. The four outcomes can all
be distinct.

## Scope and verification

The [branch proof](../../../Rule30/BobbinLogicReturnCyclerTwinPulseFork.lean)
also handles arbitrary common suffixes. The
[train proof](../../../Rule30/BobbinLogicReturnCyclerTwinPulseForkTrain.lean)
shows periodicity, input size, exact subsequent states and the next selection.
Both programs, the trigger and the initial count are installed before
execution. The construction consumes the program banks. It does not regenerate
them or prove a universal simulated machine or a physical Rule 30 realization.

An independent literal queue replay covers both triggers, all five count
residues and the four selections above.

```sh
python3 -m research.bobbin.logic_return.bobbin_logic_return_cycler_twin_pulse_fork 8
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_cycler_twin_pulse_fork
```
