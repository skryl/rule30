# The same control rule on every turn

The [five-cell example](README.md) shows two consecutive choices with uncomplemented selectors. Here is the underlying rule for an arbitrary row. It can be read at any two-tick interval.

## Which value controls which operation?

Use the current row $X$. Let $C=X_1$ be the register, $B=X_0$ and $D=X_{-1}$ the two physical inputs, and $E=X_2\lor X_3$ the current enable. Denote the row two ticks later by $Y$. Sites 2 through 5 supply two polarity bits

$$
\mu=(X_4\lor X_5)\land(X_3\oplus\neg X_2),\qquad
\nu=(X_3\lor X_4)\land(X_2\oplus\neg\mu).
$$

The [local calculation](../../../Rule30/GridFeedbackLocal.lean) gives three simultaneous outputs.

$$
\begin{aligned}
Y_1 &= D\oplus(E\land(C\oplus\neg B)),\\
Y_3 &= C\oplus\mu,\\
Y_2\lor Y_3 &= (C\oplus\mu)\lor(B\oplus\nu).
\end{aligned}
$$

Thus $C$ participates in the current write when $E$ is high. It also reaches site 3, where it helps determine whether **the new result $Y_1$** will participate in the following write. That second path remains active even when $E$ is low.

A diagnostic that flips $C$ alone always flips $Y_3$. It reverses the enable of the next write precisely when $B=\nu$. One tick after $Y$, the new site-2 value is $Y_1\oplus(Y_2\lor Y_3)$. Its dependence on $Y_2$ alone switches every time $C$ is flipped. The [intervention tests](../../../Rule30/GridFeedbackTransfer.lean) check all these claims.

## An arbitrary four-input function can make the choice

Use the [GridLogic layout](../grid_logic/README.md) with four data toggles at $-6$ through $-9$. Here the [program](../../../Rule30/GridFeedbackRelayCode.lean) occupies $-10$ through $-48$, followed immediately by free toggles $w_0,w_1,\ldots$ starting at $-49$.

For each function $F$ a single program works on all 16 assignments. At tick 49, $C=F$ on that assignment, $E=1$, and $\mu=0$. At tick 51 site 3 holds $F$. Changing $w_0$ at installation reverses the enable at 51 **exactly on the assignments with $F=0$**. The enable determines whether the result at 51 contributes to the write at 53. See [the program check](../../../Rule30/GridFeedbackRelay.lean) and [the full statement](../../../Rule30/GridFeedbackStation.lean).

The five-input installation in the main note selects one of two of these starting programs on the all-zero assignment. Their first 38 bits coincide. The final toggle and 21 subsequent toggles together program the later three-input operation.

## What can the untouched tape supply?

Number turns from zero, at ticks $49+2j$. On turn $j$, changing $w_{2j}$ first reaches site 0. Changing $w_{2j+1}$ first reaches site $-1$. Both preserve the current register and everything to its east. The first change reverses $Y_2$. The second reverses $Y_1$ while leaving $Y_2$ unchanged. All four assignments to $(Y_1,Y_2)$ occur with the same earlier register readings. This follows from [first arrivals](../../../Rule30/GridFeedbackTurns.lean) and [independent settings](../../../Rule30/GridFeedbackIndependent.lean).

The raw input view gives an additional identity. Put $q=w_{2j}$, $r=w_{2j+1}$. For $j>0$, fix every earlier digit except $w_{2j-1}$. This last digit independently reverses $C$. There are bits $\alpha,\beta,\gamma,\mu,b$ fixed across all eight assignments to $(C,q,r)$ such that

$$
\begin{aligned}
Y_1 &= r\oplus\gamma\oplus((C\oplus\alpha)\land(q\oplus\beta)),\\
Y_2\lor Y_3 &= (C\oplus\mu)\lor(q\oplus b).
\end{aligned}
$$

The two equations describe the **same row**. The first uses the [odd-tick product law](../grid_product/GATES.md). The second follows by fixing $C=\mu$ and using the free toggle at site 0. At $C\ne\mu$ the enable is already high. [The prefix proof](../../../Rule30/GridFeedbackPrefix.lean) and [the joint calculation](../../../Rule30/GridFeedbackMix.lean) make the common choice of polarities precise.

Both equations have a $Cq$ term. Their XOR cancels that term. Consequently, the bit physically visible at site 2 one tick later is affine in $(C,q,r)$ when this prefix is fixed.

## How often can a direct link continue?

Fix any block of $n$ turns starting at turn 2 or later. For the enable at turn $j+2$, two fresh positions $w_{2j+1},w_{2j+2}$ can set sites 3 and 2. The first can reverse site 3. The second can then reverse site 2 while leaving site 3 fixed. Exactly three pairs give a high enable.

Successive tests use disjoint pairs. Vary just those $2n$ positions and hold everything else fixed. Each specified enable pattern with $h$ highs occurs for exactly $3^h$ of the $4^n$ tapes. In particular, $3^n$ tapes keep every direct link. [The count](../../../Rule30/GridFeedbackCount.lean) enumerates ordinary inputs. It does not supply a fixed repeating word that forces the same choices for arbitrary prior data.

A similar argument explains the [limit on transparent carries](../../../Rule30/GridFeedbackLimit.lean). At turn $j+3$, vary $w_{2j+1},w_{2j+2},w_{2j+4}$. The first two make $X_4\lor X_5$ high on exactly three pairs. On each of those pairs, the third digit reverses $X_2$ without changing $X_3,X_4,X_5$. Hence $\mu=1$ on exactly three of the eight assignments. At the third carry in the main example, those three positions are the raw inputs $x,y,r$.
