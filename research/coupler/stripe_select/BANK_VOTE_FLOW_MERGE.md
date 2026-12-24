# Joining two transfer chains

Draft research goal. Choose a finite initial block so two [transfer
chains](BANK_VOTE_FLOW.md) from the same moving slot at different
dates reach one layer on the same tick. They would then share the
same operands, guards and physical path forever.

Each layer has its own guard ray. Its incoming dates only depend on
initial cells strictly east of that ray. The two exit dates preserve
their order. To join the chains it suffices to find a deeper layer
with a smaller gap. An extension of the initial block can then repeat
the process without changing either arrival at that layer.

## Forcing the gap to shrink

Suppose no western extension shortens a positive gap g. Set the
guards on the later path to exit immediately forever. The earlier
path must do the same. This temporary infinite preparation is for
the contradiction only. Both physical guard columns stay low.
The permanent high on the far eastern ray forces an adjacent high
on the right of the later column. Left permutivity then forces an
alternating half-line reaching both columns. Their separation g
must be even.

Reverse the initial bit on a later guard ray and resume immediate
exits on the following layers. Both paths wait for precisely one
tick. Then each has a permanently low physical column one site
farther east. The bit just west of either pulse has to be the
complement of the bit two sites east one tick later. Compare two
choices for the pulse date. The first two changed rays cross the
same stationary strip, so the original bit two sites east of the
later pulse must be constant. It has a high western neighbor, so
it must stay low. We can therefore choose paired pulses with 1010
to the right of each changed cell.

## Remaining proof

At the pulse date, recover the western half-line from the new
stationary columns by inverting two ticks. The expected first break
in alternation is five sites west of each pulse, with a ten-cell
prefix 1000111010. The [inverse boundary theorem](../../../Rule30/CouplerStripeGate.lean)
would then require the breaks to be 4g sites apart. Their actual
separation is g. Finish this contradiction, truncate the choice of
initial cells at the meeting layer and verify the common future.
