# Generating site data and proof certificates

[Build guide](../guide/build.md) · [Research experiments](../research/README.md) · [Tests and replays](../tests/README.md) · [Lean proofs](../Rule30/README.md)

Run these commands from the repository root. The simulator in [docs](../docs/)
already contains its generated files. To try an experiment by name, use
`python3 -m research rule30 000`. The scripts here rebuild shared files or
reproduce the calculations behind a proof.

## Update the study directory

After changing a title, study or experiment, refresh the Markdown catalog
and the browser's [study list](../docs/structure-studies.mjs). The
[last command](../Makefile) checks both outputs and the structure dictionary
without changing them.

```sh
python3 -m research.catalog
python3 scripts/site/structure-index.py
make research-check
```

The [structure dictionary](../guide/structures.md) has its own generator. Run
`node scripts/site/structure-guide.mjs --check` to compare it with the
[terms](../docs/structure-terms.mjs) and [scenes](../docs/structure-scenes.mjs).
Omit `--check` to rewrite it.

## Rebuild a simulator component

Use Python 3.10 or later and Node.js 20 or later. The [build guide](../guide/build.md)
covers the Python packages and native compilers. For the circuit exporters,
build the samplers with `make orbit_fast preload_fast`. The commands in this
table write to [docs](../docs/).

| Component | Command | What changes |
| --- | --- | --- |
| WebAssembly engine | `make site-kernel` | [The shell script](site/build-kernel.sh) compiles [the C kernel](site/lab_kernel.c) into [kernel-binary.mjs](../docs/kernel-binary.mjs). It uses Clang for wasm32, LLD and GNU base64. |
| Storage and readback circuits | `make site-storage` | Builds the native samplers and runs the [data exporters](site/) listed in the [Makefile](../Makefile). These include initial rows, clock tables and sampled traces. |
| Bit queues and alarm retries | `python3 scripts/site/send-data.py` | [send-data.py](site/send-data.py) prepares the initial cells and detector words. |
| Two-stage halt transfer | `python3 scripts/spruce_row.py` | [spruce_row.py](spruce_row.py) writes the [common starting row](../docs/halt-transfer-input.mjs) for both inputs. |
| Single-file download | `make site-offline` | Refreshes [return constants](site/return-data.py) and uses [offline.cjs](site/offline.cjs) to package [the ZIP](../docs/rule30-lab.zip). Node must be able to load esbuild. |

Four other exporters support a read-only comparison. Once the samplers
are built, choose the check you need. The counter check replays
long Rule 30 runs. Omit `--check` only when updating the corresponding asset.

```sh
make orbit_fast preload_fast
python3 scripts/site/five-feedback.py --check
python3 scripts/site/counter-feedback.py --check
python3 scripts/site/parity-strips.py --check
python3 scripts/site/queue-diagram.py --check
```

These compare the [five-rule recipe](../docs/five-feedback.mjs),
[binary counter rows](../docs/counter-feedback.mjs), [parity strips](../docs/parity-strips.mjs)
and [queue diagram](../docs/queue-readout.svg). Use [the site tests](../tests/README.md#simulator-and-browser)
to check how the browser reads the data.

### Rebuild the offline lab

Install the bundler in a temporary folder so a checkout stays clean.
The browser test needs Playwright and Chromium on the same machine.
The archive contains the simulator, fonts, licenses and inputs. The book,
recording and external source links open online.

```sh
tools=$(mktemp -d)
npm install --prefix "$tools" esbuild@0.25.12
NODE_PATH="$tools/node_modules:$NODE_PATH" make site-offline
node tests/site/offline.cjs
```

The offline test opens the extracted HTML with the network disabled.
It checks both WebAssembly and the JavaScript fallback.

### Record the demonstration

Serve the default program with `python3 -m http.server 3000 --directory docs`.
In a second terminal, run the [recorder](site/record.cjs) with Playwright,
Chromium and FFmpeg available. Set `CHROMIUM_PATH` if needed. The recorder
checks every tick through 316 and writes the [video](../docs/rule30-demo.mp4).
The second command converts it to the [animated preview](../docs/rule30-demo.gif).

```sh
node scripts/site/record.cjs
make demo-gif
```

## Reproduce a certificate

Lean checks the proposed witnesses independently. The [proof guide](../Rule30/README.md)
explains how to build the saved proofs without rerunning their searches.

- **Center column.** `python3 scripts/center_lift_ranks.py` prints the packed rank table for [CenterLift](../Rule30/CenterLift.lean). The [study](../research/general/lift_notes/README.md) explains the comparisons.
- **Stationary detector.** `make watch-replay` checks the saved rank trees. To search for them again, follow the [temporary-directory example](../research/watch/deadline/README.md#reproducing-the-search). It runs [watch_ranks.cpp](watch_ranks.cpp), then [watch_certificates.py](watch_certificates.py) to generate Lean files for comparison.
- **Scanner.** [verify_scanner.py](verify_scanner.py) generates proofs under `.lake/ScannerProof` from the [saved inputs](../docs/scanner-inputs.mjs). The sample checks four cases. Omit `--sample` for the separate, much longer check of all 4,096 cases.

```sh
lake build Rule30.CompassPrefixes
lake env python3 scripts/verify_scanner.py --sample
```

### Compare a gate table

The `drum_east_lamp_*` scripts print Lean source. Run them as modules so
Python can find both the research code and the shared helpers. For example,
compare the synthesis table byte for byte without replacing the proof.

```sh
python3 -m scripts.drum_east_lamp_synthesis | cmp - Rule30/DrumEastLampStreamLogicTable.lean
```

| Generator | Saved certificate |
| --- | --- |
| [Write gates](drum_east_lamp_gates.py) | [Gate routes](../Rule30/DrumEastLampGateTable.lean) |
| [Paired input routes](drum_east_lamp_stream.py) | [Stream](../Rule30/DrumEastLampStreamTable.lean) |
| [Conditional shifts](drum_east_lamp_branch.py) | [Branches](../Rule30/DrumEastLampBranchTable.lean) |
| [Additional routes](drum_east_lamp_extra.py) | [Extra routes](../Rule30/DrumEastLampExtraTable.lean) |
| [Three-bit register](drum_east_lamp_register.py) | [Register taps](../Rule30/DrumEastLampThreeTable.lean) |
| [Ten transition layers](drum_east_lamp_layers.py) | [Short compiler](../Rule30/DrumEastLampShortTable.lean) |
| [Eight fixed layers](drum_east_lamp_fixed.py) | [Two-copy compiler](../Rule30/DrumEastLampDoubleTable.lean) |
| [Three-input functions](drum_east_lamp_synthesis.py) | [Logic synthesis](../Rule30/DrumEastLampStreamLogicTable.lean) |
