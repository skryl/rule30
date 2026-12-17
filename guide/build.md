# Build and run locally

[Reading guide](../README.md#reading-guide) · [Run the simulator](https://rule30.computer/)

Run the commands from the root of the repository. The [research index](../research/README.md)
groups each study with its scripts. For an older command such as
`python3 rule30.py 000`, use `python3 -m research rule30 000` instead. The launcher
also accepts the original filename with its extension. Generated Lean certificates
and dated checkpoints retain the commands used at the time.

## Quick start

The reference simulator needs only Python 3.10 or later.

```sh
python3 -m research rule30 0101 --ones 2 --steps 8
python3 -m research rule30 000
```

The first command reads a tape that grows indefinitely. The second detects
the empty tape at tick 12. The printed tape is computed by the independent
tag interpreter. The Rule 30 simulation supplies the observed bit or halt.

Build the search runner with GNU Make and GCC with OpenMP. It selects
AVX-512, AVX2 or a 64-bit scalar kernel at runtime.

```sh
make fast pass_fast
python3 -m research pass_search
./fast --rules '11,' --width 6 --period 6 --detector 4 --stride 10 --bound 2 --steps 2 --threads 4
```

Population and signed comparison experiments also use a reverse sweep
to prepare their timing stripes. Run the same example on two backends
and compare the hashes.

```sh
make hidden_tile_pin
for backend in scalar auto; do
    printf '124916 01230123012301230\n' | ./hidden_tile_pin --backend "$backend" | sha256sum
done
```

The optional first argument is `--difference` for a signed comparison
or `--load` to supply a binary target after the clock. The default
`--backend auto` checks the CPU at runtime. With AVX-512 VBMI it
processes four cells at each of 64 consecutive inverse ticks in one
diagonal. AVX2 processes two cells at each of 32 ticks. The scalar
fallback processes 12 cells of one tick. To select a specific vector
kernel use `--backend avx512` or `--backend avx2`.

To check the proofs, install [Lean via elan](https://lean-lang.org/install/).
The project pins Lean 4.19.0 and uses only its standard library. Z3 is
needed for the SMT search and the comparison tests.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
make check
```

`make proofs` builds the Lean library. The
[namespace audit](../tests/Namespace.lean) checks the combined dependencies
of every theorem in `Rule30`, including private lemmas. It fails on any
axiom outside `propext`, `Classical.choice` and `Quot.sound`.
[Individual reports](../tests/Audit.lean) give the dependencies of the
main results. A clean build checks more than a thousand modules, including
all 132 cases of the header theorem in the Lean kernel. Allow time for
the first build. Lake caches the results for subsequent runs.

`make test` runs the Python and native tests. `make check` also
compares the Lean and Python latch and wire encoders for all words of
length at most five, the two-way encoders and decoders through length
three, 37 command and register encodings and 36 detector cases
against independent light cones.
No solver result is assumed by a Lean proof.

## Running the site locally

For offline use, extract [the ZIP](../docs/rule30-lab.zip) and open the single
HTML file. The simulator, fonts, inputs and interactive lessons are
self-contained. The source links, recording and PDF open online.

To run directly from this repository, serve the static [docs](../docs) folder with `python3 -m http.server 3000 --directory docs`.
No build step or server computation is required. The browser uses a
WebAssembly SIMD kernel for larger runs. An equivalent JavaScript path
works without SIMD. The [build notes](../scripts/README.md#rebuild-a-simulator-component) explain how to
regenerate the kernel and the offline archive.
GitHub Pages serves this folder from `main`. The local fonts include their licenses.

Run `make site-check` with Node.js 20+ to compare JavaScript with the Python
encoders and exact physical cones. `make site-browser` also exercises the UI
with Chromium and the Playwright Node module available to Node. Set
`CHROMIUM_PATH` for a nonstandard system browser location. To exercise the
deployed project path, run `node tests/site/site_browser.cjs https://rule30.computer/`.

See the instructions for [typesetting the book](../paper/README.md) and
[recording the simulator](../scripts/README.md#record-the-demonstration).
