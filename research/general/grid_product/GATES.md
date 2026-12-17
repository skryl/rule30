# The gate and the two comparisons

Use the [packet and dates](README.md) from this study. All of the identities below refer to the original Rule 30 update $x'_i=x_{i-1}\oplus(x_i\lor x_{i+1})$. The formulas describe several ways to read the same evolution.

## A gate in the current row

Fix a tick and write $A=x_1$, $B'=x_0$, $C=x_{-1}$, $D=x_{-2}$, $U=x_2$ and $V=x_3\lor x_4$. Let the address be one when $U=V$.

* When the address is zero, set $S=B'$ and $R=C$.
* When the address is one, set $S=C$ and $R=B'$.

The following table supplies three bits.

| $U$ | $V$ | $\alpha$ | $\beta$ | $\gamma$ |
| --- | --- | --- | --- | --- |
| 0 | 0 | $\neg R$ | $\neg R$ | 1 |
| 1 | 0 | $\neg R$ | 1 | $\neg R$ |
| 0 | 1 | $\neg R$ | 0 | 1 |
| 1 | 1 | $R$ | 0 | $R$ |

Three ticks later, site 1 contains

$$
D\oplus\gamma\oplus\big((A\oplus\alpha)\land(S\oplus\beta)\big).
$$

Equivalently, $\mathrm{keep}=S\oplus\beta$ and $\mathrm{data}=D\oplus\gamma\oplus(\alpha\land\mathrm{keep})$. The remaining bit $R$ is called `side`. The table still applies if we substitute any of the eight possible assignments to $A,S,D$ while keeping every other cell fixed. This diagnostic tests the physical use of the previous result. See [the three-tick expansion](../../../Rule30/GridProductLocal.lean), [the substitution test](../../../Rule30/GridProductPhysical.lean) and [the operation decoder](../../../Rule30/GridProductOperation.lean).

## Which input can change the operation?

At tick $B+t$ the next three literal positions $w_t,w_{t+1},w_{t+2}$ first reach sites $0,-1,-2$ respectively. Here “reach” describes the rightmost possible effect of changing one digit. The physical value at each site can also depend on earlier data.

Suppose the address is $q$. Compare the current tape with a second tape differing only at $w_{t+q}$. At the current tick the two runs agree on every site from 1 eastward. Thus their addresses and incoming results agree. Their `keep` bits are opposite. Changing $w_{t+2}$ instead reverses the next result without changing the next three-tick address. The [arrival proof](../../../Rule30/GridProductTape.lean) and [address proof](../../../Rule30/GridProductSteer.lean) hold for arbitrary unmentioned data.

There is a particularly useful comparison that always changes the **second** digit $w_{t+1}$. This switches site $-1$ while holding sites $0,1,2,\ldots$ fixed. It switches `keep` exactly when the address is one. In symbols,

$$
\mathrm{keep}(w)\oplus \mathrm{keep}(w\text{ with }w_{t+1}\text{ flipped})=q=\neg x'_3.
$$

The last equality follows directly from Rule 30 at site 3. It connects the local address to a fixed one-cell observation. The address is also sensitive to the **preceding tick's** site 1. Flipping only that earlier value changes $U$ and leaves $V$ fixed. That last test is a diagnostic edit. The two tapes in the displayed equality are ordinary unedited evolutions. See [the branch identities](../../../Rule30/GridProductBranch.lean).

## How much freedom is there?

At ticks $B+3j$, the resulting operations form one continuous chain. Every finite sequence of $n$ triples `side, keep, data` occurs on exactly one length-$3n$ input prefix, with arbitrary continuation. To see why, first fix the previous prefix. Each of the next three digits independently sets the rightmost remaining physical bit. The operation table including `side` is invertible in these three physical bits. Induct over turns using [uniqueness](../../../Rule30/GridProductPrefix.lean) and [coverage](../../../Rule30/GridProductCoverage.lean).

This is a statement about the entire input family. Synthesizing one prescribed program by inversion may require a history of the evolution. The [memory bound](MEMORY.md) concerns the forward map from unprocessed literal inputs to later decisions, without specifying a program in advance.

## A second clock and higher-order interactions

Observe site 1 every two ticks from $B$ and call the successive readings $Y_j$. The same orbit satisfies

$$
Y_{j+1}=w_{2j+1}\oplus\gamma\oplus
 \big((Y_j\oplus\alpha)\land(w_{2j}\oplus\beta)\big).
$$

For $j>0$, these three mask bits depend only on the packet and digits **before** $w_{2j-1}$. Varying $w_{2j-1}$ reverses $Y_j$ while leaving them unchanged. This statement is about inputs placed on the original tape. The [second difference](../../../Rule30/GridProductParity.lean) gives [the general mask](../../../Rule30/GridProductMask.lean) and [the two-tick formula](../../../Rule30/GridProductOverlap.lean).

An XOR over all assignments to some chosen inputs measures their joint effect. A value of one means the resulting Boolean function contains the product of all those variables after the remaining inputs have been fixed. There are two distinct experiments.

* **Generated values.** Choose any tick $T=B+k$. In diagnostic copies of the run, set site 1 at $T$ and $T+1$ to each possible pair. Also vary $w_{k+2},w_{k+4},\ldots,w_{k+2(2^h-1)}$ at initialization. XOR the site-1 readings at $T+2^{h+1}$. The answer is one, for every setting of the other cells. The actual pair is one choice, shared across all the fresh input variants.
* **Literal values.** Choose $T=2^h+1$ with $2^h>B$. Put $d_0=T-B-1$. Vary $w_{d_0},w_{d_0+1}$ instead of editing the two generated values. Keep the same later variables and the same observation date. The answer is again one. At some earlier dates the two experiments have different outcomes.

The proofs are [the joint calculation](../../../Rule30/GridProductJoint.lean), [literal calculation](../../../Rule30/GridProductLiteral.lean) and [comparison at equal dates](../../../Rule30/GridProductDepth.lean). The [original gate calculation](../../../Rule30/GridProductOrigin.lean) also keeps the first two Peres controls as variables. With $s=2^h-B+1\ge 0$, vary those controls together with $w_0,w_2,\ldots,w_{2s-2}$. Their joint effect at tick $B+2s$ is one.

A high-order joint effect alone would be compatible with very small memory. Even the AND of arbitrarily many inputs needs just one running bit. The [prefix/suffix argument](MEMORY.md) is what rules out bounded memory here.
