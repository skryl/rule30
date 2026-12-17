# Keeping the descendants of the original input

A segment of the [five-rule FIFO](../../forward_loom_bobbin/fifo/README.md)
is **productive** if it contains any digit other than 3. For every
productive segment, a finite choice of entering cursors leaves exactly
one 4 and nothing else. This works even when the segment is a very long
word with irregular order.

Two consequences concern genuine five-rule runs.

* One can frame that segment so each copy produces exactly one chosen
  digit, or exactly `5^j` consecutive 4s. The same frame works for
  **any multiplicity** simultaneously. Every output high descends from
  data. Both controllers disappear.
* In the other direction, a single suffix can eliminate every descendant
  of an **unknown** prefix with at most L highs, at every initial cursor.
  At a common date the cursor is any chosen digit and the suffix's
  descendants include a chosen contiguous payload. Other surviving
  highs can depend on the prefix.

The full initial tape is fixed before each run. The amplification
exponent j and the bound L are chosen at installation. These results
do not give a self-renewing controller, a universal source compiler,
or a Rule 30 observation theorem.

## A quantity conserved on average

Write `C_i(w)` for the ordered list of highs emitted by w at entering
cursor i. Put

    m(w) = length(w) + count4(w) − count3(w).
    t_i  = count3(C_i(w)).

Then `length(C_i(w)) = m(w)` at **every** cursor. Raising the entering
cursor by one translates every output digit by one, so

    m(C_i(w)) = m(w) + t_(i−1) − t_i
    sum_i m(C_i(w)) = 5 m(w).

[Energy.balance and fair](../../../Rule30/BobbinLogicEnergy.lean)
prove these identities over the five residues. Therefore if no child
has smaller mass, all five have the original mass.

At any positive mass, choose a cursor putting a 4 first. Repeating
the [36-sweep multiplication](../../forward_loom_bobbin/scale/README.md)
k times forces a prefix of `5^k` copies of 4. For `m < 5^k`, some parent
in the first `36 k` choices must have a strictly smaller child. Otherwise
the mass would have stayed m through depth `36 k`, making the next
word too short. This gives [Energy.shrink](../../../Rule30/BobbinLogicEnergyGrow.lean).

The obvious application is erasure in at most `36 k m + 1` sweeps.
When the first cursor p is already fixed, take `5^k > 4 L` where L
is the original length in highs. [Energy.reset](../../../Rule30/BobbinLogicEnergyReset.lean)
takes any specified prefix and reaches any target D at **every**
date `n ≥ 144 k L + 2`, with a suffix of length at most
`60 ceil(n/2)^3 + 5 length(D.ones)`. This improves the
[quadratic delay](../../forward_loom_bobbin/recover/README.md)
to O(L log(L+2)) sweeps. This version can depend on the known prefix.

## From shrinking to a single high

Use the first strict drop along a path that had been flat. If the
smaller child is still productive, iterate. If it has zero mass,
its m digits are all 3. Raising that last entering cursor by one gives
exactly `4^m`, where the exponent here denotes repetition of a digit.

For m greater than one, a pure run can be shortened as follows.

* On a multiple of five, use the exact 35-sweep divider. The result
  has positive mass `2m/5`.
* Otherwise enter 0, then `q = 3 − m` modulo five. The first result
  is `(23)^m`. The next consists of the m consecutive residues
  `q+1,…,q+m` ending at 3. It has one more 3 than 4, giving positive
  mass `m−1`.

Thus one either stops at a single 4 or spends at most `36 k + 35`
choices reducing positive mass. [Energy.normalize](../../../Rule30/BobbinLogicEnergyNormal.lean)
bounds the full path by `(36 k + 35) m`. The [ladder and rotation
lemmas](../../../Rule30/BobbinLogicEnergyUnit.lean) account for every
digit of the ordered output.

For example, start with `01`. Entering 1 gives `13`, then entering 2
gives `4`. Two additional sweeps at 0 and 4 turn this into `23`, then
`0`. The 0 can wait at cursor 0 for any number of sweeps. Entering d
then emits exactly d.

## Realizing the choices inside the queue

For an outer cursor p and a chosen data path s of length n, calculate the
actual exit path t of the data. Use a left controller converting the
constant p path to s, and a right controller converting t back to
the constant p path. [Energy.frame](../../../Rule30/BobbinLogicEnergyFrame.lean)
makes both controllers vanish, using at most `120 ceil(n/2)^3` control
highs in total. Repeating this segment r times preserves every outer
boundary phase. Actual sweeps from cursor p therefore realize all these
histories on their own.

[Energy.copies](../../../Rule30/BobbinLogicEnergyFrame.lean) gives r
copies of any selected digit. [Energy.amplify](../../../Rule30/BobbinLogicEnergyResult.lean)
gives exactly `5^j r` consecutive 4s at every prescribed date
`n ≥ (36 k + 35) m + 3 + 36 j` for a suitable frame. The statement
includes the original binary source. Use five bits per initial high,
with a single 1 at its residue, followed by p zeros at the very end.
The next literal sweep produces the corresponding binary appendants.
The number of sweeps is a different quantity from the number of
individual source commands.

## One suffix for unknown data

[Energy.extend](../../../Rule30/BobbinLogicEnergyPulse.lean) can prescribe
the next part of one cursor trajectory while leaving **all** earlier
actions unchanged. Enumerate the finitely many initial states allowed
by L. Extend the controller for each next state, protecting the completed
erasures. [Energy.takeover](../../../Rule30/BobbinLogicEnergyOwner.lean)
then proves that from a common date onward every surviving high comes
from the same installed suffix, for every candidate.

[Energy.lock](../../../Rule30/BobbinLogicEnergyLock.lean) uses one
adjustable child per parent to force a chosen common final cursor.
[Energy.payload](../../../Rule30/BobbinLogicEnergyPayload.lean) appends
an additional controller whose action is invisible through that date.
For each possible incoming history of length n, include a packet
that returns the history and produces the payload. Repeat that packet
`5^n` times to preserve every length-n history. Concatenating these
packets leaves an intact copy of the payload on every trajectory.
This construction has no claim of a small suffix or a known payload
offset within the result.

## Infinite order and rare surviving paths

Every productive w has at least one phase history of every exact orbit
size `5^e`. For positive e, apply normalization to the concatenation
of `5^(e−1)` copies of w. A 4 moves the path `00`, so on the way to that
test there must be a first nonzero shift. The prefix before that shift
is fixed under the repeated word and the next digit cycles through five
values. [Energy.period](../../../Rule30/BobbinLogicEnergyOrder.lean)
proves the exact period, including an explicit bound on depth. Consequently
a positive power acts trivially on every finite history exactly when
w consists entirely of 3s, including the empty case. This is a statement
about a family of controllable histories.

There is also a quantitative restriction on using a generic history
to sustain growth. [Energy.count.massEq](../../../Rule30/BobbinLogicEnergyCount.lean)
gives total mass `5^H m` over all histories of length H. Yet for any
positive R, choose k with `2 R ≤ 5^k`. If

    H > 4 · 5^(36 k) · (36 k),

the fraction of histories leaving a nonempty word is at most `2 m / R`.
[Energy.density](../../../Rule30/BobbinLogicEnergyDensity.lean) proves
the integer inequality. The proof uses the concave quantity
`B² − max(B−m,0)²` with `B = 2R`. In each block of `36 k` choices
there is an [exceptional growing path](../../../Rule30/BobbinLogicEnergyPotential.lean)
that forces a definite loss in its average whenever the starting mass
is small and positive. Telescoping yields the stated bound. Survival has
probability zero under independent uniform cursors. Genuine FIFO
feedback may choose exceptional histories deterministically.

## Reproduction

From the repository root run

    python -m unittest discover -s tests/python/bobbin -p test_bobbin_logic_energy.py -v
    lake build Rule30.BobbinLogicEnergyResult

The [tests](../../../tests/python/bobbin/test_bobbin_logic_energy.py)
check all 781 words through length four, exact orbits up to 125,
mass counts through depth six, vanishing controllers, and actual
binary source runs. The [Python implementation](bobbin_logic_energy.py)
can use shorter histories when it finds a strict drop early.
