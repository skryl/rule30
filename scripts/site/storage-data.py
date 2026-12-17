"""Compile the input patches for Circuits. Every displayed tick is evolved in the browser."""
import json
from pathlib import Path
import sys

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root))

from research.general.phase_memory import phase_memory
from research.general.bank import recurrent_bank
from research.general.ruler import ruler
from research.general.ruler_return import ruler_return
from research.general.seven import seven


def seven_input():
    cases = [seven.seed(seven.conjunction(), (q >> 1, q & 1)) for q in range(4)]
    first = cases[0]
    assert all((x.start, x.left, x.right) == (first.start, first.left, first.right)
               for x in cases)
    # Encode the six possible literals, never a truth table in both arguments.
    literals = {"0000": "0", "1111": "1", "0011": "x", "1100": "X", "0101": "y", "1010": "Y"}
    return {
        "pattern": "".join(literals["".join(v)] for v in zip(*(x.data for x in cases))),
        "start": first.start,
        "left": first.left,
        "states": seven.A7.words,
    }


def signed():
    # Compare each tap to the calibrated phase of the lower bits.
    taps = phase_memory.digits(5)
    return {
        "header": phase_memory.RUN,
        "patches": [phase_memory.full_phase(z) for z in range(-4, 5)],
        "taps": taps,
        "basis": ["".join(phase_memory.forward(k, d+1)[0] for k in range(1 << i))
                  for i, d in enumerate(taps)],
    }


data = {
    "signed": signed(),
    "bankPrefix": recurrent_bank.seed(0, 0, 24).data,
    "rulerTaps": ruler.taps(6),
    "delays": ruler_return.WAIT,
    "sevenInput": seven_input(),
}
(root / "docs" / "storage-data.mjs").write_text(
    "// Generated input layouts and tap addresses. See scripts/site/storage-data.py.\n" +
    "".join(f"export const {k}={json.dumps(v, separators=(',', ':'))};\n"
            for k, v in data.items()))
