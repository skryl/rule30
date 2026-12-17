import Rule30.BobbinLogicBranchCode
import Rule30.BobbinLogicBranchSharp
import Rule30.BobbinLogicBranchTriple

/-! The finite-depth phase actions of the original five-rule FIFO.

* `Branch.characterize` gives exact simultaneous child constraints.
* `Branch.pair` and `Branch.noTriple` identify the independent branch limit.
* `Branch.feedback` and `Branch.exactCode` classify the free increments.
* `Branch.sharp` gives the least universal exponent at every depth.

These assertions concern cursor actions on every finite history. The
generated words below that history can differ from the target words. -/
