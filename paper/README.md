# Reproducing the preprint, whitepaper and screen recording

The [six-page proof](https://rule30.computer/rule30-proof.pdf) uses a single, self-contained [LaTeX file](proof.tex). Run `make short-proof` with pdfLaTeX and Latin Modern. The author link points to [Aleksey Skryl](https://github.com/skryl). The proof links use the exact Git commit that was checked. To check the reduction alone, run `lake build Rule30.TrackPairReadSnapshotTheorem`. To check the comparisons, run `lake build Rule30.TrackPairReadSnapshotOrbit Rule30.TrackSnapshotCookAllCM Rule30.TrackSnapshotLimitCost`.

## Complete whitepaper

Run these commands from the repository root. The PDF uses Node 20+, XeLaTeX,
TikZ, Open Sans and DejaVu Sans Mono. The sample strips, opcode table and ASCII
table are generated from the same Rule 30 engine used by the lab.

```sh
make whitepaper
```

The [paper](https://rule30.computer/rule30-computer.pdf) starts with the
[goal and reading guide](https://rule30.computer/rule30-computer.pdf#page=2).
In `computer.tex` the proof revision pins every source link and the
chapter order determines the page numbers. `guide.tex` introduces
the target and provides a two-page directory.

| Part | Source files |
| --- | --- |
| Programs and finite control | `programs.tex`, `states.tex` |
| Signals and feedback | `signals.tex`, `travel.tex` |
| Memory and writes | `memory.tex`, `rewrites.tex`, `routing.tex`, `decisions.tex`, `select.tex` |
| Timing and arithmetic | `control.tex`, `returns.tex`, `timing.tex`, `branches.tex`, `transfers.tex`, `comparisons.tex`, `equality.tex`, `walk24.tex` |
| Growing storage | `growth.tex`, `access.tex`, `wordcycle.tex`, `expansion.tex`, `watched.tex`, `deadline.tex`, `stations.tex`, `pulse.tex`, `pairread.tex`, `feedback14.tex`, `slots.tex`, `tide.tex` |
| Scans and transformations | `scans.tex`, `links.tex`, `observation.tex`, `bounds.tex`, `sweeps.tex`, `tagqueue.tex`, `alarms.tex`, `flags.tex`, `detection.tex`, `trials.tex`, `oscillators.tex`, `direct.tex` |
| Six routes, the universality proof and limits on local signals | `paths.tex`, `universality.tex` |

Each chapter starts a page. A chapter ID links its entry in the guide to
the text regardless of page order. The figure generator `traces.mjs`
checks the diagrams against the physical runs before typesetting. That
includes the returning pair, three sweeps, computed enable, gated edge,
stationary readouts and all seven passes of the growing word. It also
checks the new pairs, the returning seven-cell reader, the first write,
the moving marker and the hexadecimal detector on both outcomes.
The four-cell Rule 110 figure samples the actual 16-cell packets from
one run, with their physical codes checked against the decoded ring.
Additional traces check the four-state register, readback after a reset,
stationary samples and the timing of stored decisions. They also check
both comparison examples, the Gray-code updates and the two probe
cards, and generate the moving receiver's trace. The gate windows, recurring
equality, two-word scans and ternary branches are checked as well. The final checks cover the walk,
allocation and reuse, remote width control, two cyclic tag traces and the
same physical pulse on a marked and an unmarked input. Bell gate samples,
stationary reports and single-cell diagnostics are also checked.
The flag chapter checks all four storage times on a common seed.
The Seed comparison reconstructs both detector histories from the
common Lean strip, checks the two first contacts and draws the last
ten rows of each window.
The single-site example checks all 486 readings for each input.
The oscillator chapters draw two pairs of 13-cell windows on consecutive
ticks. The generator checks both eleven-tick blocks on each central
column and the first disagreement in each ordinary and edited run.
To check the finished PDF's outline, internal links,
page numbers and source paths locally, install PyMuPDF and run
`python3 paper/check_pdf.py` from a checkout containing the pinned revision.
When republishing, update the page links in the root README as needed.

## Recording the simulator

To record the simulator install Playwright and Chromium as described in
the root README. FFmpeg with libx264 is also required. The recording script
uses Playwright's virtual clock to capture all 316 ticks exactly once,
plus short holds before and after execution. The embedded GIF is a shorter,
lower-frame-rate preview of the recording. Neither file is loaded by the
simulator.

```sh
node paper/record.cjs https://rule30.computer/
make demo-gif
```

Omit the URL to record a local copy on port 3000. Keep the default
program selected. The script checks every tick number and the final output.

## Rebuilding the offline simulator

The site in `docs` runs without a build. A packed WebAssembly kernel
accelerates larger experiments. To regenerate the checked-in binary from
`lab_kernel.c`, install Clang with the wasm32 target and LLD, then run
`make site-kernel`. JavaScript provides an equivalent fallback for
browsers without WebAssembly SIMD.

To regenerate the single-file download, use Node 20+, esbuild 0.25.12
and Python 3. The export includes the program constants, templates,
fonts, font licenses and CSS. The PDF, recording and external source
links still need an internet connection.

```sh
tools=$(mktemp -d)
npm install --prefix "$tools" esbuild@0.25.12
NODE_PATH="$tools/node_modules:$NODE_PATH" make site-offline
node tests/offline.cjs
```

The last command needs Playwright and Chromium. It extracts the archive,
disables networking, loads the extracted HTML in memory and checks the fast and
fallback implementations. Rebuild after changing any simulator file.

## Regenerating the Readback circuits

Run `make site-storage` to regenerate the storage, memory, growth and
controller tables in `docs/`. They hold initial conditions, compiler constants and
tap positions. [four-data.py](four-data.py) packs the 48 initial program
columns from the [Lean dictionary](../Rule30/CompassFourTable.lean).
[watch-pace.py](watch-pace.py) shares equal subtrees of the [pace proof](../Rule30/WatchTreePace.lean) to certify silence from simulated passes.
The browser computes the reported cells from the seed.
The parity player reconstructs a moving register strip and a fixed detector
strip from the initial row and only two boundary bits per tick. Run
`make orbit_fast` and `python3 paper/parity-strips.py --check` to verify
those measurements against the full light cones. Regenerate without
`--check`. The program tests also compare both strip digests, all 155
two-high FIFO classes and the assisted source traces.

`make site-check` compares 4,668 memory and readback rows against independent
Python encoders and the native orbit runner. Use `make site-browser` to
test the controls and layout, then rebuild the offline copy as above.
