# What the first full Queue clearance can tell us

The [Trail comparison](../trail/README.md) works with a receiver
that accepts **only the raw initial Bobbin tape**. It needs no
separate comparison pins or labelled delay lengths. Its schedule
is recoverable from length and ordinary Queue age. An obstruction
shows why changing just the threshold or rank cannot extend this
first-clearance method to every X/Y input.

## The first legal contact

For an initial tape u let E be its standard radix-eight launch age,
P = 2⁷⁴, and r any nonnegative integer. This [installer](../../../Rule30/CouplerFitBoard.lean)
uses the same moving program slot and two fixed periodic exteriors
for all inputs. It computes

    n = floor((|u|+68)/100)
    j = 780n + 202
    Q = 2^(30n+107+10r)
    threshold = P · 2^j Q

Choose the first strobe t = P·s at or beyond that threshold
when t = 33D + 2 for some positive D and the moving Queue band
strictly above tap j through the source has completely reset.
The reset condition says nothing about the bit on tap j itself.
The [proof of minimality](../../../Rule30/CouplerFitBand.lean) applies on
the actual fitted orbit. The [closed form](../../../Rule30/CouplerFit.lean)
used in preparation is

    K = Q + 1 + ((25E+2) mod 33)
    t = P · (2^j K − E)

The incoming data bit is the parity of K. The next eligible
clearance comes 33·P·2^j ticks later and gives the opposite bit.
The chosen size-only threshold was selected to match Trail's
comparison. It is part of the physical preparation.

On the [labelled subfamily](../../../Rule30/CouplerFitTrail.lean), this
is precisely a Trail installation with a length-only extension.
The actual comparison lamp from command 260n+67 reaches the
receiver after all earlier writes. Site 2 gives 00 exactly on
eventual exhaustion. On those runs the contact occurs after
the actual empty launch by a factor greater than 2048.

## Why a different threshold alone cannot suffice

For arbitrary raw tapes the [answer](../../../Rule30/CouplerFitSignal.lean)
depends only on E mod 33. In particular XX0 and YY0 both stay
quiet, although XX0 empties in 23 commands.

A broader [collision](../../../Rule30/CouplerFitTriple.lean) applies to
**every** common lower time bound, any common residue of the
strobe count modulo 33 and any fixed rank j ≥ 3 times the tape
length. Prepend X^(5m) for any m ≥ 0 to each row below, then add
the same trailing zero.

| Remaining records | Eventual exhaustion |
| --- | --- |
| XXXXX | Yes |
| XYXXY | No |
| YYXYY | Yes |

The three launch ages increase and have the same residue modulo
33. At each first eligible clearance, the absolute stream age
is the corresponding launch age plus the elapsed strobe count.
These three absolute ages are ordered. Their total span is at
most one eligible period. All three absolute ages agree modulo
that period. Thus at least one adjacent pair has **identical
absolute age** and opposite exhaustion outcomes.

Even a test on the [entire future moving upper half](../../../Rule30/CouplerFitLimit.lean)
of the ordinary Queue from the chosen instant cannot distinguish
that pair when aligned at the tap. A different western preparation,
an earlier observation, partial clearance,
or a source-dependent choice of rank is outside this result.

## Check

```sh
lake build Rule30.CouplerFitLimit
python3 -m unittest discover -s tests -p test_coupler_fit.py
```

The finite checks search the 33 candidate clearances directly,
compare the result with the independent Trail formula and test
collisions. Their timing calculations omit the full raw light cone.
