# Computed controls for a second write

A first sweep updates three physical cells. Two more sweeps compute
a Toffoli target from those first writes on the same rays. The
first nonlinear operation leaves both controls available and writes
two adjacent cells. **Their equality enables the next gate.** That
decides whether later changes to the controls can affect the target.

This works for any finite array size. Each run starts with a single
finite patch between periodic tails. Both nonlinear operations recur
without any external input. Replacements below are separate tests
of the physical dependencies.

There are two packet sets sharing the geometry. One supplies all
eight possible triples. The other also carries a NAND result into
the next instruction. The two sets are used in separate orbits.

## A worked example

```sh
python -m research nand_fuse triples 001 010 111 000
python -m research nand_fuse triples 010 --first 0 011 --second 0 001
python -m research nand_fuse triples 010 --first 0 010 --second 0 001
python -m research nand_fuse nand 01 10 11 00
python -m unittest discover -s tests -p 'test_nand_fuse.py'
lake build Rule30.NandFuseInput
```

Each triple gives the old target followed by the two old controls. Both controls flip. The first target toggles
when the first old control is zero. Here are the first four
instructions of the ordinary calculation.

| Old | First writes | After controlled OR | Enable | Final target |
| --- | --- | --- | --- | --- |
| 001 | 110 | 010 | 1 | 1 |
| 010 | 001 | 101 | 1 | 0 |
| 111 | 100 | 100 | 1 | 1 |
| 000 | 111 | 011 | 0 | 0 |

The next two commands test the enable. In both tests the second
input triple is 001. With first triple 011 the second operation
is disabled and leaves target 0. With first triple 010 the second
operation is enabled and writes 1. Changing one earlier control
changes this later decision even when the later target and both
later controls are held fixed.

The replay simulates the compact layout literally, 324 ticks per
instruction. Optional changes use zero-based instruction numbers.
The simultaneous layout below has extremely large spacings and is
covered by the proofs.

## The triple instruction

In instruction $i$ use right-moving addresses $L=-498i-404$,
$L+3$ and $L+4$. Address $a$ means physical site $a+t$ at tick $t$.
Add $324i$ to the relative ticks in the table.

| Tick | Observations in the same three cells |
| --- | --- |
| 286 | Independent input $(d,a,b)$ |
| 287 | $V=(p,q,r)=(d\oplus\neg a,\neg a,\neg b)$ |
| 289 | $(p\oplus(q\lor r),q,r)$ |
| 291 | Left target $p\oplus(q\land r)$ |

All eight $V$ are achieved by the ordinary program. To request
$(p,q,r)$ load $(p\oplus q,\neg q,\neg r)$.
The output at 291 is a Toffoli target. Setting $r=1$ makes it a
controlled NOT with control $q$. At 289 both controls are still
present with their original values. The theorem at 291 concerns
the target only.

The mechanism is visible on the row at 287. The nine consecutive
bits starting at $L$ are

$$p\;1\;1\;q\;r\;0\;0\;0\;0.$$

In the right-moving frame write $F$ for one tick of Rule 30.
A two-tick calculation on any row $u$ gives

$$
(F^2u)_L=u_L\oplus
\big([u_{L+1}=u_{L+2}]\land(u_{L+3}\lor u_{L+4})\big).
$$

The first equality test succeeds. At tick 289 the equality test on
the same two sites gives $\neg(q\land r)$. Thus the second gate
cancels the first toggle precisely when one control is set. This
derivation uses the actual cells written in the previous operation.

For the diagnostic at tick 286 independently set the old bits to
$(d',a',b')$ while holding the rest of the row fixed. The first
triple becomes $(d'\oplus\neg a,\neg a',\neg b')$. This distinguishes
the two direct control inversions from the first target mask, whose
copy of $\neg a$ is already carried by nearby cells.

For the stronger diagnostic, replace all three first writes at 287
by arbitrary $(p,q,r)$. The table from 287 onward still holds.
Replace the next triple as well, now by $(u,v,w)$ at 289. The
result is

$$u\oplus\big(\neg(q\land r)\land(v\lor w)\big).$$

In these tests the rest of the row stays fixed. The known nine-bit
context suffices to prove both equations. Replacing the triples has no effect on the next instruction
register or any unread packet.

## The NAND stream

Use $L=-498i-393$ for this packet set. Each instruction receives two
bits $(z,y)$ from its packet. The ongoing selector $x$ is the output
of the previous NAND. Its first value is chosen in the initial row.

| Tick | Action |
| --- | --- |
| 36 to 37 | A literal NOR with inputs $\neg x,0$ writes $x$ |
| 266 | Storage ray $L$ holds $z$ |
| 267 | $L,L+4$ hold $\neg z,x$ simultaneously |
| 277 | $L,L+3,L+4$ hold $(z\oplus x,x,y)$ |
| 279 | $(z\oplus x\oplus(x\lor y),x,y)$ with enable $\neg x\lor y$ |
| 281 | Left target $z\oplus(x\land y)$ |
| 282 | Left target $\neg z$ |
| 324 | The register for the next packet is $\neg(x\land y)$ |

Changing the actual NOR answer alone to $b$ substitutes $b$ for
$x$ in the rest of the table. All later packets stay in place.
At 277 the three outputs can also be replaced by $(p,q,r)$.
The next triple is $(p\oplus(q\lor r),q,r)$ and its enable is

| Original selector and operand | Enable computed from the replacement |
| --- | --- |
| $x=y$ | $q\lor\neg r$ |
| $x=1,y=0$ | $r$ |
| $x=0,y=1$ | $\neg(q\land r)$ |

Just as in the other stream, the next target uses this enable with
the OR of the two controls read at 279. It also works after replacing
all three of those cells independently. The NAND value is carried by
another part of the signal. Editing the late triples alone preserves
the outgoing NAND.

## Simultaneous arrays

The compact programs use 498 cells per packet, a four-cell register
and 324 ticks per instruction. Unused positions on the left repeat
one fixed packet. On the right the exterior is blank. To set the
NAND selector independently, allocate three packets per logical cell,
starting with selector 1. The pairs $(0,\neg x),(z,y),(0,0)$
set the selector, run the requested operation and restore selector 1.

The sparse layout uses a selection of these three-packet slots.
For the triple stream the same spacing is used to align times.
Let

$$
P(i)=2^{407+498i},\quad K(0)=0,\quad J(i)=3K(i)+1,\quad
K(i+1)=K(i)+P(J(i)).
$$

Use packet $J(i)$ for logical cell $i$. For an array through
index $n$ the common origin of sweep $h$ is

$$324J(n)+hP(J(n)).$$

Add the offsets in the corresponding table to that origin. Each
sweep has finished before the next one starts. Read the first writes
on one sweep. On the next sweep see the same triple and perform
the controlled OR. On a third sweep read that result and the enable,
then perform the second gate. The underlying cells continue evolving
between reads. The right suffix returns to the required phase.

A single comparison can replace the whole first vector on the same
row. The changed vectors, intermediate states and enable bits are
retained at every subsequent visit. A later simultaneous replacement
of all second inputs also works, leaving the enables computed from
the first vector. The proofs use disjoint short light cones and a
period bound valid for the modified rows themselves.

## Scope

The earlier computations decide later writes to the same storage.
The triple stream has a fixed register. The NAND stream carries its
own separate result onward. The late outputs do not currently redirect
that register or program a new packet. The synchronous spacing is very
large and the inter-sweep waits use suffix returns. The construction
does not establish universal computation.

## Proofs

All names are under `Rule30.NandFuse`.

| File | Results |
| --- | --- |
| [NandFuse](../../../Rule30/NandFuse.lean) | Packet validity and local certificates |
| [NandFuseLogic](../../../Rule30/NandFuseLogic.lean) | `two_ticks`, `chain`, `composed`, `toffoli` |
| [NandFuseTransfer](../../../Rule30/NandFuseTransfer.lean) | `source`, `complete`, `resume` |
| [NandFuseRun](../../../Rule30/NandFuseRun.lean) | `initial`, `Trace.full`, `Trace.writes`, `choices` |
| [NandFuseDates](../../../Rule30/NandFuseDates.lean) | `Array.common` and `Array.separated` |
| [NandFuseJoint](../../../Rule30/NandFuseJoint.lean) | `Array.joint`, `Array.independent` |
| [NandFuseBank](../../../Rule30/NandFuseBank.lean) | `Array.sweeps`, `Array.change_all` |
| [NandFuseToffoli](../../../Rule30/NandFuseToffoli.lean) | `Array.Triples.valid`, `encode_all`, `staged` |
| [NandFuseTriples](../../../Rule30/NandFuseTriples.lean) | `Array.Triples.event`, `Event.replace` |
| [NandFuseWhole](../../../Rule30/NandFuseWhole.lean) | `toffoli_array`, `arbitrary_array`, `persistence`, `changed_twice`, `resume` |
| [NandFuseInput](../../../Rule30/NandFuseInput.lean) | `Array.Triples.preloads` |
