# The newly written 2 controls a fixed detector

[Chain](../../../Rule30/TagRelayApexShuttleChain.lean) links the literal
[X/Y loader](../shuttle_load/README.md) to two physical pin tests
on the **same fixed-exterior encoding**. The ordinary WX case includes
`u = 001001`. The XX comparison includes `u = 000011`. Both allow
arbitrary extra multiples of five in each of the three X gaps.

Let S be the work station given by `layout(raw).station` and
w the number of X/Y records. At tick `541959*w+440031`, the raw bit
at S+42512 is low on WX and high on XX. Use the low value. This takes
no change on WX and one site change on XX. After 101928 ticks the FIFO
is 123 and after another 541959 ticks it is 232. The first newly
appended 2 is now at the head.

At tick `541959*w+1523949`, the same site holds a low control.
Two ordinary Rule 30 futures from this point differ initially at
just that site. [Twice](../../../Rule30/TagRelayApexShuttleTwice.lean) gives
the pending state 101928 ticks later and the guarded terminal bit
4437600 ticks later.

| Delivered bit | Pending queue | Terminal guard | Fixed detector |
| --- | --- | --- | --- |
| 0, ordinary | 321 | 01 | First match at the uniform date |
| 1, edited | 322 | 11 | No match in the future |

`Uniform.unedited`, `difference`, `timing` and `suppressed` give the
physical connection. Times in `timing` are measured from the second
test and converted back to the absolute uniform date. The comparison
uses no further edits. The horizon remains ten physical FIFO pops
after the literal scan.

```
lake build Rule30.TagRelayApexShuttleChain
python3 -m unittest discover -s tests -p test_tag_relay_apex_shuttle_chain.py
```

The test executes the compiled command scripts for both choices.
The common-tail detector and exact causal claims are proved in Lean.
