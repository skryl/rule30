# Reproducing the whitepaper and screen recording

Run these commands from the repository root. The PDF uses Node 20+, XeLaTeX,
TikZ, Open Sans and DejaVu Sans Mono. The sample strips, opcode table and ASCII
table are generated from the same Rule 30 engine used by the lab.

```sh
make whitepaper
```

The [paper](https://rule30.computer/rule30-computer.pdf) starts with the
[goal and reading guide](https://rule30.computer/rule30-computer.pdf#page=2).
The source follows the same order. `computer.tex` sets the proof revision
and layout. `guide.tex` introduces the question. `programs.tex`,
`signals.tex`, `memory.tex`, `rewrites.tex`, `control.tex`, `returns.tex`,
`growth.tex`, `expansion.tex` and `watched.tex` group the
constructions by function. `paths.tex` closes with design limits, five
research paths and the proof obligations they share.

Each chapter starts a page. A chapter ID links its entry in the guide to
the text regardless of page order. The figure generator `traces.mjs`
checks the diagrams against the physical runs before typesetting. That
includes the returning pair, three sweeps, computed enable, gated edge,
stationary readouts and all seven passes of the growing word. It also
checks the new pairs, the returning seven-cell reader, the first write,
the moving marker and the hexadecimal detector on both outcomes.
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
tap positions. The browser computes the reported cells from the seed.
`make site-check` compares 1,796 memory and readback rows against independent
Python encoders and the native orbit runner. Use `make site-browser` to
test the controls and layout, then rebuild the offline copy as above.
