# Reproducing the whitepaper and screen recording

Run these commands from the repository root. The PDF uses Node 20+, XeLaTeX,
TikZ, Open Sans and DejaVu Sans Mono. The sample strips, opcode table and ASCII
table are generated from the same Rule 30 engine used by the lab.

```sh
make whitepaper
```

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

Run `make site-storage` to regenerate `docs/storage-data.mjs` from the
independent Python encoders. It holds the physical inputs, tap positions
and calibration bits for the signed register, bank, returning gate and
seven-state formula. The browser evolves Rule 30 to compute the displayed
samples. `make site-check` compares 64 rows with independent replays.
Run `make site-offline` after updating the browser files.
