"""Build four one-turn column traces for the browser. Run after make orbit_fast preload_fast."""
from base64 import b64encode
from hashlib import sha256
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from research.tempo.field_carry_ping.compass_bell_crest_tempo_field_carry_ping import PERIOD as P, STATION, chime, peal, recur, supply, scan
from research.general.orbits.orbits import sample, EXE
from research.general.rule30.rule30 import Row


def column(word, turns):
    if not EXE.is_file():
        raise RuntimeError("Build orbit_fast first")
    controls = chime.menu(recur.literal(peal.deck(word)), turns+1)
    data = supply(controls, "auto")
    row = Row(data+"01", -len(data))
    mode, raw = sample(row, ((t, STATION, 1) for t in range(P*turns)))
    bits = "".join(raw)
    print(mode, word, len(bits), scan(bits), flush=True)
    return bits


def frames():
    # 100101 reaches all four (incoming selector, fresh operand) pairs.
    raw = column("1", 6)
    controls = peal.deck("1")
    result = {}
    for k in range(6):
        incoming = "0" if not k else str(1-int(raw[(k-1)*P+9228]))
        key = incoming + controls[k]
        value = raw[k*P:(k+1)*P]
        assert result.setdefault(key, value) == value
        assert int(value[8435]) != int(key[1])
        assert int(value[9228]) == (int(key[0]) ^ int(key[1]))
    assert len(result) == 4
    return result


def verify(table, word):
    turns = len(peal.deck(word))+2
    raw = column(word, turns)
    incoming = "0"
    for i, b in enumerate((peal.deck(word)+"10")):
        block = table[incoming+b]
        assert block == raw[P*i:P*(i+1)]
        incoming = str(1-int(block[9228]))
    return sha256(raw.encode("ascii")).hexdigest()


def packed(bits):
    return b64encode(int(bits[::-1], 2).to_bytes((len(bits)+7)//8, "little")).decode("ascii")


if __name__ == "__main__":
    table = frames()
    spec = {"period": P, "site": STATION, "reference": packed(table["00"])}
    # Save differences from the first physical turn of type 00. Never store report dates.
    spec["changes"] = {key: [i for i in range(P) if bits[i] != table["00"][i]]
                       for key, bits in sorted(table.items())}
    path = ROOT / "docs" / "ping.json"
    path.write_text(json.dumps(spec, separators=(",", ":"))+"\n")
    for word in ("0", "101"):
        print(word, verify(table, word), flush=True)
