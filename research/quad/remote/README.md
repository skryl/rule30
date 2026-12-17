# Two stored bits return to the 272-tick station

The [stationary controller](../station/README.md) reads two independently
set input sites. Both answers reach cells well beyond the initial word.
**At tick 3299 the station computes XNOR of these two records.** In a
comparison copy, replacing only the two records at tick 544 gives the
same truth table. Ten complete reads between storage and retrieval give
zero in all four cases.

One orbit also contains working copies of the gate at unbounded physical
locations. At any such copy, a change to either record reverses the result
there and at every later copy in a specified sequence. These copies
are at different sites. Returning an unbounded sequence of ever farther
records to the original detector at site 1 remains open.

## Replay the stationary read

Run `python3 -m research quad_remote --check` to check all ordinary and diagnostic
cases. The program evolves a packed Rule 30 row. It checks the stationary
detector at every tick and verifies the complete right-hand word at each
round boundary.

| Command | Input sites | Replacements |
| --- | --- | --- |
| `python3 -m research quad_remote 01` | 01 | None |
| `python3 -m research quad_remote 01 --mode issue` | 00 | Site 1 at ticks 35 and 307, stopping at storage |
| `python3 -m research quad_remote 01 --mode records` | 00 | Sites 510 and 238 at tick 544 |

The low bit of `0x1c7c1310000831ad` supplies site 1. Replace sites
18 and 50 of this word by p and q. Everything to the right of site
61 is blank. The station supplies the same controlling half-line for
all inputs.

| Tick | Ordinary behavior |
| ---: | --- |
| 35 | Site 1 holds p. |
| 307 | Site 1 holds q. |
| 544 | Site 510 holds p. Site 238 holds q. |
| 579 through 3027 | All ten samples at intervals of 272 ticks are zero. |
| 816 through 3264 | The complete 13-cell carrier is 4521 at all ten boundaries. |
| 3299 | Site 1 holds one exactly when the two stored bits agree. |
| 3328 through 3528 | Twenty-one consecutive flight readings carry XOR. |
| 3536 | The same controller can start another round. |

For input 00 the first report is at tick 3299. Change only one record
at tick 544 and there is no report through tick 3535. Change both and
the report returns. Independent replacements of the **earlier answers**
at ticks 35 and 307 also set sites 510 and 238 as requested at tick 544.
These are separate comparisons. They do not assume that no other cell
carries the information.

## Earlier writes have dedicated rays

The kth answer appears at site 1 at tick 272k+35. Follow a ray moving
one site right at every tick. At tick 272n the answer from visit k<n
has a record at

    1 + 272n − (272k+35).

These records need not hold their original values between observations.
Their causal distinction persists. Compare two streams of substitutions
that first differ at k, allowing every subsequent answer to be replaced
independently. At each later boundary the rows differ on that ray and
agree everywhere farther right. No substitution is needed for the
ordinary run.

A common delayed read recovers all n answers in chronological order.
Take a blank right tail above site r and any m ≥ r+272n+14. At
site 1+2^m the answers appear at ticks 2^m+272k+35. Each carries the
same 26-site marker. Its neighboring gate uses the answer one tick later.
After 239 ticks the incoming carrier shows its complement. Three ticks
later a physical NOR gate receives zero and the complement, restoring
the answer on its next tick. All these statements hold simultaneously
for every earlier sample, including independent comparison writes.

## Later locations use earlier results

For a fixed seed, let D(k) = 2^(r+272(k+1)+14). The kth answer appears
at site 1+D(k) at tick D(k)+272k+35. At the next location, site
1+D(k+1), a NOR gate writes this same answer 29 ticks before the
next sample there. A separate comparison replaces only the earlier
site at its sampling tick. This changes the indicated later gate at
the next location. The proof covers all k, with no additional writes
in each comparison.

The two-record XNOR also repeats in full. Fix m ≥ 3706 and let D=2^m.
For any nonnegative integer l, observe the same stationary interval
translated by lD in both space and time. The records, the XNOR, all
21 outgoing readings and every detector check during the 2992 ticks
beginning at relative tick 544 obey the same laws. Replace only the
two records at the copy with l=1. All copies with l≥1 now obey the
XNOR truth table for the replacement bits.

The delay follows from the triangular Rule 30 update on right-moving
rays. A block of m rays behind a blank front returns after 2^m ticks.
The proofs keep enough rays to include the whole required observation
window. The Python replay covers the short, original run. The long
return times are handled symbolically in Lean.

## Lean entry points

Import `Rule30.Quad.RemoteFar`. The following names are in
`Rule30.Quad.Remote`.

| Module | Result |
| --- | --- |
| Remote, RemoteTrace | Preserving a valid controller after record edits and checking every detector tick |
| RemotePair | `Pair.inputs`, `separate`, `issued`, `stored`, `changed` |
| RemoteGate | `Pair.autonomous`, `first_signal`, `remote` |
| RemoteStore | `Store.ordinary`, `stored`, `remains`, `fresh` |
| RemoteReplay, RemoteActive | `Store.window`, `batch`, `unbounded` |
| RemoteChain | `Store.schedule`, `physical`, `single`, `next_gate` |
| RemoteFar | `Pair.distant_read`, `isolated`, `altered`, `distant_comparison` |
