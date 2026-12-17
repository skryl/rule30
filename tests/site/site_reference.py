"""Reference comparison for the static simulator. Invoked by tests/site/site.mjs."""
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.general.rule30.rule30 import Row
from research.general.register.register import compile_gates, compile_fold, compile_nand
from research.general.carrier.carrier import gate
from research.general.counted.wire import encode
from research.general.counter.fanout import code

cases = json.load(sys.stdin)
samples = 0
for case in cases:
    kind, data, frames = case["kind"], case["data"], case["frames"]
    if kind == "program":
        row = compile_gates(case["arg"], data)
    elif kind == "unary":
        row = compile_fold(case["arg"], data)
    elif kind == "nand":
        row = compile_nand(data)
    elif kind == "wire":
        row = encode(data)
    elif kind == "toffoli":
        row = Row(data[:2]+"1"+data[2])
    elif kind == "carrier":
        row = gate(*data)
    elif kind in ("copies", "counter"):
        row = code(len(data)).encode(data)
    else:
        raise ValueError(kind)
    assert Row(**case["seed"]) == row, (kind, data)
    lo = min(x for x, _ in frames)
    hi = max(x+len(bits)-1 for x, bits in frames)
    rows = row.cone(lo, hi, len(frames)-1)
    for t, ((site, bits), line) in enumerate(zip(frames, rows, strict=True)):
        assert tuple(map(int, bits)) == line[site-lo:site-lo+len(bits)], (kind, data, t)
        samples += len(bits)
print(f"JavaScript and Python agree on {len(cases)} seeds and {samples:,} physical cell reads")
