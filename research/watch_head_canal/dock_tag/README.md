# Identify each reached command from fixed sites

The moving Queue commands in [Dock](../dock/README.md) have a
stationary readout. Pack absolute sites 1 through 23, lowest site first.
A match identifies a live tap. Its data bit is the complement of site 0.

| Packed sites 1 through 23 | Queue tap | Command |
| ---: | ---: | ---: |
| 747 | 4 | 1 |
| 951019 | 10 | 3 |
| 5030635 | 16 | 5 |

All other values mean no trial. No clock, initial row, source length
or previous state enters this readout. The same three entries work on
the two-letter and three-letter boards, for arbitrary zero padding.

In the namespace `Sentry.Canal.Dock.Tag`, `correspondence` gives the exact
biconditional through the first alarm inclusive. A reported tap and
letter occur exactly at the matching command, with `Inspection` proving
the physical position of the live Queue tap, the raw command transition,
and the absence of any earlier mark. `decision` relates the original
15-site alarm to a reported one. `negative` gives the correspondence
at **every** tick on an all-zero input. `latest` specializes to 00b.

Before the opening tick, site 10 rules out all labels. In the active
interval, the kernel checks a packed scan at every tick of the zero
reference. The current and later input rays stay strictly below site 1
until the current decision, so all 23 identifying sites agree with
the reference. After the last negative decision, the terminal lock
never again visits 747 on sites 1 through 11. Removing the four
transient words 666, 1713, 1120 and 1472 suffices to certify this
with a one-step invariant. The companion script checks the 163
reachable phase and word pairs directly.

Run `python -m research watch_head_canal_dock_tag 001` to display
the tick, tap and letter. `python -m unittest discover -s tests -p
'test_watch_head_canal_dock_tag.py'` also replays both two-letter
contacts by ordinary evolution.

The first alarm is the endpoint for the positive correspondence.
The placements cover two or three candidate letters followed by
arbitrarily many zero symbols. Extending the number of candidate
letters still requires a construction of further tap words.
