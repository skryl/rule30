# One column, an unbounded temporal decoder

[Post.detects](../../../Rule30/PentaPostPulse.lean) gives a single fixed observer of a single fixed site for the [timed five-rule source](../tempo/README.md). For each two-counter program and initial state, the only varying object is a finite Rule 30 seed on a blank background. The observer takes the chronological bits at site zero. It tests every sample. A positive result occurs exactly for terminating instances, and then occurs arbitrarily late. Every test is negative on nonterminating instances.

**The work is external.** The decoder reconstructs the entire input and uses unbounded arithmetic and Rule 30 predictions. In particular, it can predict every tested raw bit before receiving it. The construction gives no local oscillator break, finite-state readout or transmission of new information from the far-right contact back to the station. A reported bit can refer to a moving contact far in the laboratory future.

## The temporal identity

Take any initial row zero at strictly positive sites. Write `q[d]` for the observed bit at site zero after `d` ticks and `r[d,t]` for the bit at site `t-d` after `t` ticks. Negative-index rays vanish. Rule 30 gives

```text
r[d,d]   = q[d]
r[d,t+1] = r[d,t] XOR (r[d-1,t] OR r[d-2,t])
```

To translate from the crossing to a requested time `T`, XOR the parenthesized bits over the interval from `min(d,T)` up to but excluding `max(d,T)`. This mask uses only samples strictly before `d`, by recursion on the ray index. [Post.exact](../../../Rule30/PentaPost.lean) proves that `q[d] XOR mask` equals the requested cell. The formula works in either time direction.

Taking `T = 0` reconstructs the western seed at site `-d`. [Post.realizes and Post.unique](../../../Rule30/PentaPostTape.lean) give an exact one-to-one correspondence between infinite traces and western preparations for the fixed blank east. The required west tail is eventually periodic exactly when the decoded bits at time zero are eventually periodic. Finite support requires those decoded bits to become identically zero. Consequently, prescribing an infinite temporal stream leaves no additional western cells free for an independent task.

## Locating the requests

The [preparation](../../../Rule30/PentaPostMount.lean) translates the ordinary initial literal `10 ++ w ++ header ++ 1` west so that its rightmost high starts at site `-|w|`. This uses only the input and the fixed header. The first high at the station comes at time `|w|`. [Post.loaded](../../../Rule30/PentaPostLead.lean) recovers all of `w` from earlier samples before any query can be due. [Post.opened](../../../Rule30/PentaPostAlarm.lean) excludes accidental earlier queries, including in the initial blank interval.

The [two moving taps](../visits/README.md) for command `n` have ranks `3n+1` and `3n+2`. Each rank fixes a ray. The crossings occur in increasing rank order. [Post.follow](../../../Rule30/PentaPostFollow.lean) carries the original two-register calculation through the stationary observation stream, translating each query by the temporal identity. The next requested head and its polarity are fixed by strictly earlier samples. [Post.event](../../../Rule30/PentaPostAlarm.lean) proves the exact positive dates, including the absence of extras between them. The [final specialization](../../../Rule30/PentaPostPulse.lean) fixes both the table and the reporting calendar. Its crossing dates can vary with the embedded input.

At every such crossing, the site where the ray began was outside the initial literal, on blank western tape. [Post.raw_forecast](../../../Rule30/PentaPostPulse.lean) therefore predicts the current bit exactly using the time-zero mask. No independent live signal is needed for the final XOR.

## Limit on finite summaries

[Post.unbounded](../../../Rule30/PentaPostMemory.lean) rules out a fixed-size summary that could answer **all subsequent target times** on an arbitrary ray of **every finite seed with blank east**. The decoder may additionally know the ray index, target time and current raw bit. Even a summary allowed to inspect the entire infinite stream fails if it must serve all these targets on the given ray.

The proof uses [translations of time slices of one finite board](../../../Rule30/PentaPostPhases.lean). At panel intervals, shifting by `2^r` places flips the bit on ray rank `r`. Two distinct phases among `0..2^r` must eventually disagree, however late one starts looking. For a summary with `m` values, choose `2^r ≥ 2m`. Two phases then coincide in their summary and crossing bit, but need different masks arbitrarily late. [Post.recent](../../../Rule30/PentaPostMemory.lean) specializes this to any fixed recent window. These are general decoding limits. They leave open a finite detector for a designated subset of inputs and one prescribed query per ray.

## Replay

```sh
python -m research penta_post
python -m unittest discover -s tests -p test_penta_post.py
```

This small replay uses a one-bit dummy header, a table supplied to the reader, word `1` and appendants `01` and empty. The initial literal `10101` starts at site `-5`. Direct Rule 30 light cones supply the site-zero trace. The external decoder recovers the input from it and uses a clipped moving frame to compute masks. The three head samples at ticks 29, 34 and 42 are `0,1,1`. Their masks are `1,1,0`, so the decoded heads are `1,0,1` at moving contact times 1281, 57345 and 81921. The final two heads are freshly appended. The tests also check full small table headers, exhausted tapes, exact temporal inversion and the unreduced target times of the example. The universal construction is established by Lean and is outside the scale of this replay.
