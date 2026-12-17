# Choosing the return time while links are built

A single installation accepts any **finite number of independent
requests**. The first active request determines how many fresh links
are built before launch. Later requests cannot change the report.
If all requests are off, the clock stays quiet forever.

The receiver reads site zero on every ordinary tick from initialization.
It stops at the first three consecutive zeros. No observer selects
a station or an inspection time.

## Three requests

The following board uses a period-533 western field and a blank east.
The installer writes each of the three input blocks independently,
including those after an active request. Here `?` permits either value.

| Requests | Selected cycle | Fresh links to launch station | Launch station | First 000 ends |
| --- | ---: | ---: | ---: | ---: |
| `1??` | 1 | 3 | 123 | 753 |
| `01?` | 5 | 15 | 615 | 2,365 |
| `001` | 29 | 87 | 3,567 | 12,037 |
| `000` | — | 135 on idle route | — | Never |

| Request | Initial sites | Cells that change between the two codes |
| --- | --- | ---: |
| First | 1–274 | 84 |
| Second | 275–830 | 273 |
| Third | 831–4,166 | 1,666 |

All eight assignments have been replayed with the native runner.
The four-request search gives cycles 1, 5, 29, 173 with idle endpoint
205. For `0001` the packet returns across 519 freshly repaired links
and site zero first reads `000` ending at tick 70,069.

## Why multiple launch times work

Let S(k) be the [idle strip](../climb_return/README.md) for k cycles.
Raising one bit at P(k) = 139k + 135 in S(k) starts the return.
The proof leaves everything **beyond** P(k) free. Thus a row that
agrees with S(k) up to P(k) exclusive and has a high there always
reports on tick 403k + 350.

Choose increasing request cycles k and a larger idle count m.
For each request take the interval just after the preceding P through
the current P. The off code is that interval of S(m). The on code
is the corresponding interval of S(k) with the last bit raised.
Require S(k) to agree with S(m) through the preceding P.

* [Board](../../../Rule30/CanalClimbBoard.lean) proves that the first active
  interval completes the required prefix. No branch in the encoder
  tests for an earlier active request.
* [Blocks](../../../Rule30/CanalClimbBlocks.lean) proves that each interval
  contains a cell which distinguishes its input on every assignment
  of the others. Both alternatives in one block can differ at many cells.
* [Request](../../../Rule30/CanalClimbRequest.lean) identifies an actual signal
  at tick 16k, with b = 123k. Immediately east of the 93-bit header,
  sites b+94 through b+135 read 41 zeros followed by a one. Every
  earlier cycle has the correct header and lacks that trigger. Site
  zero reports after the packet traverses the fresh links.

## Why arbitrarily many blocks exist

Start with infinitely many candidate counts. Pick the next request
cycle k. Among the remaining counts keep an infinite subset agreeing
on the finitely many cells through P(k). Repeating this for the chosen
number of requests leaves a possible idle count. [Plan](../../../Rule30/CanalClimbPlan.lean)
also allows any lower bound on the earliest request cycle.

The [finite test](../../../Rule30/CanalClimbFinite.lean) only compares cells
east of zero. An effective search tries m in increasing order. For
each m it takes the earliest compatible k at each stage. Choosing an
earlier k shortens the agreement needed at the next stage, so this
greedy search cannot discard a feasible list of the required length.

This is a family of finite installations. The input selects blocks
before execution. A live Queue still needs to generate the request
and keep supporting new trials without a preassigned last cycle.

```sh
lake build Rule30.CanalClimbFinite
make orbit_fast
python3 -m research canal_climb_choice 001
python3 -m research canal_climb_choice 0001
python3 -m unittest discover -s tests -p test_canal_climb_choice.py
```
