# Repeated tests with both unary registers intact

The [direct replay](TWIN_GATED_BUNDLE_CHAIN.md) uses two or three tests.
The Lean result works for every finite depth K. It takes one finite
initial patch on the same fixed periodic backgrounds for each input
and depth. The choice of branch is absent from the extension algorithm.

## Two representations of one physical state

Let the input be (i, j) with front bias B. Number the admissions from
r = 0 to K. At each one, the rear train contains max(j−r, 0) pulses.
With front reference B + 1,171r, the extra front count is
i + max(r−j, 0). On this convention the operation decrements a positive
rear and increments the front only when the rear is zero.

With reference B + 1,172r, the front reads i − min(j,r) as long as
this is nonnegative. This is the simultaneous conditional subtraction
convention. The first overdraw occurs exactly when r = i < j. A
physical guard reports whether the updated front is zero after each
legal step. Both conventions use exactly the same initial row.

## How the bridge works

Four selectors leave the rear with 70 padding pulses plus the
modified count. The HOLD record adds 21, then three Turn records add
90. The bridge thus restores the rear marker and the full width of the
admission interface. The front gains 118 and 477 pulses through HOLD
and Turn. A fixed inverse phase of 181 pulses places both trains back
at the required alignment. This is part of the encoding. There is no
inverse operation in the execution or the observation procedure.

For a row with K bridges, the encoder sees the earlier layers through
a fixed shift of 2,715 ticks per bridge. All debit observations belong
to that one row, at increasing ticks separated by 14,865 and sites
decreasing by 6,931. Early contacts carrying the rear sign are in
reverse stage order. Signs also reappear at the moving front, where
they can be sampled after the unary front marker.

## Lean entry points

The prefix of the module names below is
`Rule30.BobbinRelayRailTwinStageTurnGatedBundle`.

| Module | Result |
|---|---|
| `StreamPlan`, `StreamCard2` | The 2,619-ray HOLD record returns the 22-trit rear marker. |
| `ChoiceChain` | `hold` strengthens the front marker. `adapter` handles arbitrary legal selector and inverse phase counts. `again` restores the original admission interface. |
| `ChoiceChainSource` | `funded` retains both registers at any depth. `nested` and `sight` relate earlier stages to ordinary forward Rule 30 samples. |
| `ChoiceChainRead` | `sign`, `counts`, `changed` and `first` characterize the physical reads and first refused debit. |
| `ChoiceChainShared` | `shared` proves common exterior and coordinates. `less` compares all inputs in a square on a shared schedule. `two` instantiates the compact replay. |

Depth K adds 21,796K cells to the finite patch and supplies K+1
tests. The [aligned construction](TWIN_GATED_BUNDLE_CHAIN_ORBIT.md)
removes this depth limit for the comparison. The unary rear input
already encodes the sequence of signs. A backward-ordered contact cannot
serve as a signal caused by a later debit. The remaining need is an
autonomous return that uses a newly computed result to choose the next
operation on the rear.
