# When would one copy of each input suffice?

The [unconditional result](SELECTOR.md) displays all Boolean functions
of k inputs in a single Rule 30 space-time diagram. It uses many copies
of each input bit. A seed with exactly one occurrence of each variable
would give *strong completeness* in the terminology of
[Castronuovo, Dennunzio and Margara](https://arxiv.org/abs/2610.34096v1).
The all-arity question for Rule 30 remains open.

The [weighted encoder](ADDRESS.md) can feed a receiver every address exactly once across the input assignments. The universal receiver construction across all widths remains open.

## A sufficient test

Take any positive number of independent neighboring input bits and
put a zero immediately to their west. Put a fixed finite pattern to
their east. Fill both tails with zeros. Can we choose that pattern
and a single time so that **every assignment comes back with the
extra zero changed to a one**, reading the whole register one site
farther east per tick? The pattern and time may depend on the width
only.

If this works at every width, one copy of each input suffices. In fact
the test is equivalent to a stronger, reversible form of computation.
The proof does not assume that an experimenter supplies new bits during
the run.

## The reversible version

Use an arbitrary target bit, a spare bit of either value, and k
independent inputs. Pick one finite exterior per k. For every Boolean
function f there must be a tick determined by f alone when the
register has this form.

```text
west                                          east
initial    target             spare   inputs   fixed exterior
read       target XOR f(x)    spare   inputs
```

At tick t every reading moves t places to the east. The spare bit
is restored even when its initial value is unknown. The exterior is
allowed to change. The inputs and the spare need only be restored at
the designated reading ticks.

[Theorem gates_iff](../../../Rule30/TransitSingleCopy.lean) proves
equivalence with the single-toggle test. In one direction choose
f constantly one, then start the target low. In the other direction
the toggle gives a return for every prescribed finite prefix that
changes the next bit. The [prefix theorem](../../../Rule30/TransitPhysical.lean)
turns those returns into one exterior per width that realizes all
controlled strip actions. The [toggle compiler](../../../Rule30/TransitFullGate.lean)
provides the required actions. This is also equivalent to
[odd-time returns](../../transit/parity/README.md) at every prefix.

## The same readings on a line and a ring

[The line construction](../../../Rule30/TransitSingleSeed.lean) uses
the following initial row for three inputs. The two ones mark the
ends of the consecutive input word. The initial target lies at site
zero. The finite pattern E is common to all functions and valuations.

```text
site        0 1 2 3 4 5 6
initial ... 0 1 a b c 1 E ... 0 0 0 ...
at t        f 1 a b c 1             starting at site t
```

One more argument, fixed high, supplies the eastern one. The other
delimiter is the spare. The table ignores the extra argument.
There are finitely many truth tables per arity, so all readings occur
before some finite common deadline H. A cell at t+i at tick t only
depends on initial cells i through 2t+i. A ring containing this entire
interval for every readout and the complete initial pattern therefore
works at the very same times. [Theorem complete](../../../Rule30/TransitSingleRing.lean)
proves this for every sufficiently large ring, conditional on prefix
transitivity. In particular the ring contains each input just once
per period.

Ordinary strong completeness asks only that one cell display the
function. It requires no restoration, and its readout sites need
not lie on one moving line. The converse above uses the restoration
condition. No implication from ordinary completeness back to
transitivity is claimed. Selecting a reading time also leaves open
the separate problem of autonomous computation and a local halt.
