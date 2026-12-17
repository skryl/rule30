# Tests and independent replays

[Build guide](../guide/build.md) · [Research catalog](../research/README.md) · [Data generators](../scripts/README.md) · [Lean proofs](../Rule30/README.md)

Run commands from the repository root. To check the reference simulator
with just Python 3.10 or later, run

```sh
python3 -m unittest discover -s tests -p 'test_rule30.py'
```

The [bounded search tests](python/general/test_search.py) also compare
the native implementation with Z3. After installing GCC with OpenMP
and the [Python dependencies](../requirements.txt) in a virtual environment,
run the following commands.

```sh
make fast
python3 -m unittest discover -s tests -p 'test_search.py'
```

## Choose a test

The [Python suites](python/) follow the topic folders in [research](../research/).
Use the study ID or script name to find the Python import, matching test
command and Lean references. For example, the [five-rule queue study](../research/bobbin/shunt/README.md)
tracks how two changing operands select a later command.

```sh
python3 -m research.catalog --find BOBBIN_SHUNT
python3 -m unittest discover -s tests -p 'test_bobbin_shunt.py'
```

To run a whole topic, point discovery at its folder. For example,
`python3 -m unittest discover -s tests/python/bobbin -v` runs the
[five-rule queue tests](python/bobbin/). Some cases skip a native replay
when its executable is missing. Use `make all` to build the standard
executables and install the [Python dependencies](../requirements.txt)
before running the larger suites.

| Scope | Command | Coverage |
| --- | --- | --- |
| Research layout | `python3 -m unittest discover -s tests -p 'test_research_layout.py'` | Script names, links in the notes and guides, generated topic pages and the short launcher |
| Study indexes | `make research-check` | Markdown catalog, browser study directory and structure dictionary |
| Python and native tests | `make test` | Builds the standard native tools and runs Python discovery |
| Formal proofs | `make proofs` | Full Lean build, [namespace audit](Namespace.lean) and [individual axiom reports](Audit.lean) |
| Combined checks | `make check` | Proofs, Python discovery, the stationary detector replay and two Lean–Python comparisons |

The site, optional replays and browser tests below have separate commands.

## Lean and Python comparisons

The two small Lean programs run inside their matching Python tests.
[DrainReplay](DrainReplay.lean) emits compiled rules and a seed.
[OneReplay](OneReplay.lean) consumes pairs of rows supplied by the test.
Build their dependencies first so both Lean comparisons and the native
checks are enabled.

```sh
make orbit_fast
lake build Rule30.DrainCompiled Rule30.OneClock
python3 -m unittest discover -s tests -p 'test_drain.py' -v
python3 -m unittest discover -s tests -p 'test_one_counter.py' -v
```

The first three comparisons below use the modules from `lake build`.
The signed counter replay uses `make orbit_fast`. The rank check reads
Lean source files directly.

| Command | What it checks |
| --- | --- |
| `python3 tests/crosscheck.py` | [Executable Lean encoders and detectors](crosscheck.py) against the scalar simulator |
| `python3 tests/crosscheck_sheet.py` | [Time columns](crosscheck_sheet.py) for 85 programmable six-label gates |
| `python3 tests/crosscheck_column.py` | [Complete two- and three-label inputs](crosscheck_column.py) in a slower optional replay |
| `python3 tests/double_counter_sweep.py` | [Signed counter layouts](double_counter_sweep.py) at each tick and after a full return |
| `python3 tests/tide_certificate.py` | [Reconstructed rank witnesses](tide_certificate.py) against the constants in [TidePlate](../Rule30/TidePlate.lean) and [TideIndex](../Rule30/TideIndex.lean) |

Only the first two scripts in this table run under `make check`.

## Native replays

The [C++ checks](native/) include independent implementations for selected
studies. `make watch-replay` compiles the [rank-tree verifier](native/watch_certificate.cpp)
in a temporary directory and checks the saved certificates. The separate
`make replay` target runs the [exterior search comparison](native/exterior_replay.cpp)
and requires a CPU with AVX-512F and POPCNT.

For a smaller example, feed all 1,024 combinations of an instruction byte
and a two-bit input into the [packet checker](native/dual_replay.cpp).
The [study](../research/general/dual/README.md#independent-checks) explains the
longer optional `--direct` run.

```sh
out=$(mktemp -d)
g++ -std=c++17 -O3 tests/native/dual_replay.cpp -o "$out/dual_replay"
python3 -m research dual --cases | "$out/dual_replay"
```

## Simulator and browser

These checks use Node.js 20 or later. Run a single replay directly
without a browser. The five-rule test also launches Python.

```sh
node tests/site/site_snapshot.mjs
node tests/site/test_counter_feedback.mjs
node tests/site/test_five_feedback.mjs
```

The three checks cover the [current-row reader](site/site_snapshot.mjs),
[binary counter arithmetic](site/test_counter_feedback.mjs) and
[five-rule queue feedback](site/test_five_feedback.mjs).

- `make site-check` builds its native prerequisites and runs the [structure checks](site/structures.mjs) and [simulator suite](site/site.mjs). The suite calls Python references for [rows](site/site_reference.py), [programs](site/program_reference.py) and [storage](site/storage_reference.py).
- `make site-browser` adds [Chromium tests](site/site_browser.cjs) with Playwright. Set `CHROMIUM_PATH` for a nonstandard installation. To rerun just the browser checks, use `node tests/site/site_browser.cjs`. It starts its own local server.
- `make book-browser` checks the [book](../paper/README.md#check-an-edition-before-publishing) and opens its [interactive links](site/book_links.cjs) in Chromium. It needs PyMuPDF and a checkout containing the cited revisions.
- `node tests/site/offline.cjs` extracts the [offline archive](../docs/rule30-lab.zip) and checks it in Chromium with networking disabled. After a simulator change, [rebuild the archive](../scripts/README.md#rebuild-a-simulator-component) first.
- `node tests/site/site_port.mjs` runs the optional [extended sweep](site/site_port.mjs) of the port controls.
