# Reproducing the whitepaper and screen recording

Run these commands from the repository root. The PDF uses Node 20+, XeLaTeX,
TikZ, Open Sans and DejaVu Sans Mono. The figures, opcode table and ASCII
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
node paper/record.cjs https://skryl.github.io/rule30/
make demo-gif
```

Omit the URL to record a local copy on port 3000. Keep the default
program selected. The script checks every tick number and the final output.
