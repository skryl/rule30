"""Browse the research studies and build the Markdown topic indexes."""

import argparse
from collections import defaultdict
from dataclasses import dataclass
import html
import json
from pathlib import Path
import re

from research import REPO_ROOT

ROOT = REPO_ROOT / "research"
PUBLIC_TITLES = json.loads((ROOT / "study-titles.json").read_text(encoding="utf8"))

# The directory names stay stable for imports and the simulator. The reading
# order and the titles below describe the mathematics rather than the paths.
SECTIONS = {
    "Halting tests and their assumptions": {
        "project": "Research status, open questions and proof strategy",
        "general": "Rule 30 dynamics, gates and small programs",
        "compass_queue": "Reading a cyclic tag queue at successive returns",
        "double_relay_bobbin_track": "Compiling two counters into eight cyclic tag rules",
        "track_pair_read": "Reading the eight-rule system from moving cells and fixed columns",
        "track": "Halting signals and recurring patterns on eight-rule runs",
    },
    "Cyclic tag systems": {
        "tag": "Encoding four-letter tag tables in eight phases",
        "cyclic": "Stationary reads of generated queues",
        "bobbin": "Feedback and delayed decisions in a five-rule queue",
        "forward_loom_bobbin": "Circuits and return times in the five-rule queue",
        "penta": "Encoding two counters with five binary appendants",
        "tag_relay": "How a generated bit selects the next append",
        "tag_relay_apex": "Sixteen-phase control and fixed receivers",
    },
    "Two-counter machines": {
        "two": "Counter instructions, zero tests and bounded simulations",
        "two_reach": "Boolean formulas for bounded halting",
        "two_six": "Base-six encodings of instruction histories",
        "two_ray": "Executing counter tables with an external clock",
        "two_feedback": "Reusing counter values and branch decisions",
        "double": "Signed counters and comparisons of arrival times",
        "double_relay": "Counter feedback and a fixed interpreter",
        "double_tape": "Spatial counters and conditional writes",
        "double_tape_pent": "Five-state controllers and stationary readout",
        "penta_toll_swift": "Returning bits, binary arithmetic and transfers between counters",
    },
    "Logic gates and circuits": {
        "collision": "Signal collisions, first matches and bounded verification",
        "transit": "Local transformations of controlled strips",
        "quick": "Timed gates, registers and delay lines",
        "quick_library": "Arithmetic, switching and stored operands",
        "drum": "Remote inputs to programmable Boolean gates",
        "forward": "Passing a computed bit to the next gate",
        "forward_loom": "Write-once control and repeated circuit updates",
        "forward_loom_braid": "Rule 110 gates with delayed inputs",
        "moving_reel": "Chaining Rule 110 gates through storage and return paths",
    },
    "Storage and repeated computation": {
        "compass": "Reading registers after writes and resets",
        "compass_growth": "Growing counters, transfers and zero tests",
        "watch": "Persistence and updates of register values",
        "watch_head": "Rewriting hidden bits and reading them again",
        "quad": "Paired writes and computed memory addresses",
        "march": "Stored choices and instruction selection",
        "motor": "Writing into blank space and returning stored bits",
        "moving": "Moving registers and repaired communication links",
    },
    "Signals and timing": {
        "canal": "Generating and repairing relay chains",
        "watch_head_canal": "Sending queue writes to stationary receivers",
        "coupler": "Signal reloads and one-column observations",
        "hidden_tile": "Local triggers, hidden inputs and generated branches",
        "penta_toll": "Ordered returns and fixed alarms",
        "penta_toll_east": "Eastern inputs and repeated queue pickups",
        "tempo": "Data-dependent launch times and oscillator signals",
        "track_chime": "Clock division and synchronization on the eight-rule queue",
    },
    "Halt signals and false alarms": {
        "compass_bell": "Marking commands and comparing generated records",
        "compass_bell_seven_sound": "Interrupting a local oscillator at queue exhaustion",
        "copper": "Stationary gates and delayed queue alarms",
        "copper_guard": "Recognizing packet boundaries and checking signal range",
        "flare": "Stationary clocks triggered by moving commands",
        "quick_stop": "How a mark stops a local oscillator",
        "queue_dial": "Reading generated queue heads at a fixed site",
        "queue_veto": "Rejecting false alarms at queue deletions",
        "track_flag": "Start markers and bounded-speed observers",
        "track_lyric": "Stationary receivers and one-register readers",
        "track_quorum": "False alarms and the memory needed by a detector",
    },
}

# Use the original overview when available, or a concrete worked example.
START_HERE = {
    "bobbin": "shunt",
    "cyclic": "scan",
    "double": "counter",
    "flare": "beam_dock",
    "general": "rule30",
    "project": "handoff",
    "track": "snapshot_cook",
    "two": "barrington",
}

# Accept explicit file references, including nested modules, and exact Lean
# module names. A namespace or a theorem name need not match a file.
LEAN_REFERENCE = re.compile(
    r"\bRule30/([\w/]+)\.lean\b|(?<![\w./])([A-Z]\w*)\.lean\b|\bRule30\.([\w.]+)\b"
)


@dataclass(frozen=True)
class Study:
    topic: str
    folder: str
    title: str
    scripts: tuple[str, ...]

    @property
    def key(self):
        """Keep study identifiers stable for simulator and paper references."""
        prefix = "" if self.topic in {"general", "project"} else self.topic
        suffix = "" if self.folder == "overview" else self.folder.removeprefix("study_")
        return "_".join(filter(None, [prefix, suffix])).upper()

    @property
    def path(self):
        return ROOT / self.topic / self.folder / "README.md"

    @property
    def public_title(self):
        """Use the same plain-text study titles in the catalog and on the site."""
        if self.key in PUBLIC_TITLES:
            return PUBLIC_TITLES[self.key]
        title = re.sub(r"\[([^]]+)\]\([^)]+\)", r"\1", self.title)
        return html.unescape(title.replace('`', "").replace("**", "").strip())

    @property
    def lean_files(self):
        """Return the files actually mentioned in the note, in citation order."""
        files = {}
        for path, bare, module in LEAN_REFERENCE.findall(self.path.read_text(encoding="utf8")):
            stem = path or bare or module.replace(".", "/")
            file = Path("Rule30") / f"{stem}.lean"
            if file not in files and (REPO_ROOT / file).is_file():
                files[file] = None
        return tuple(files)


def studies():
    seen = set()
    for path in sorted(ROOT.glob("*/*/README.md")):
        topic, folder, _ = path.relative_to(ROOT).parts
        header = re.search(r"^# (.+)$", path.read_text(encoding="utf8"), re.M)
        if not header:
            raise ValueError(f"No title in {path}")
        scripts = tuple(sorted(p.name for p in path.parent.iterdir()
                               if p.suffix in {".py", ".js", ".cjs"}))
        study = Study(topic, folder, header[1].strip(), scripts)
        if study.key in seen:
            raise ValueError(f"Duplicate study key {study.key}")
        seen.add(study.key)
        yield study
    missing = PUBLIC_TITLES.keys() - seen
    if missing:
        raise ValueError("Missing studies for public titles " + ", ".join(sorted(missing)))


def module_name(path):
    return ".".join(path.with_suffix("").parts)


def find(name):
    """Look up a study by ID, folder, script or a Lean module it cites."""
    key = name.casefold()
    by_module = key.endswith(".lean") or (key.startswith("rule30.") and not key.endswith(".py"))
    if key.endswith(".lean"):
        key = module_name(Path(name)).casefold()
        if not key.startswith("rule30."):
            key = "rule30." + key
    folder = key.removeprefix("research/").removesuffix("/readme.md").rstrip("/")
    matches = []
    for study in studies():
        if by_module:
            found = any(module_name(p).casefold() == key for p in study.lean_files)
        else:
            found = (study.key.casefold() == key
                     or folder == f"{study.topic}/{study.folder}"
                     or any(key in {s.casefold(), Path(s).stem.casefold(),
                                    f"{study.folder}.{s}".casefold(),
                                    f"{study.folder}.{Path(s).stem}".casefold()}
                            for s in study.scripts))
        if found:
            matches.append(study)
    if not matches:
        raise SystemExit(f"No study matches {name!r}. See research/README.md.")
    if len(matches) > 1:
        for study in matches:
            print(f"{study.key}  {study.public_title}")
            print(f"  {study.path.relative_to(REPO_ROOT)}")
        print("Run python3 -m research.catalog --find with a study ID for details.")
        return

    study = matches[0]
    print(f"{study.public_title}  [{study.key}]")
    print(study.path.relative_to(REPO_ROOT))
    tests = {path.name for path in (REPO_ROOT / "tests").rglob("test_*.py")}
    for script in study.scripts:
        file = study.path.parent.relative_to(REPO_ROOT) / script
        print(f"\n{file}")
        if file.suffix == ".py":
            print(f"  import {module_name(file)}")
            if f"test_{script}" in tests:
                print(f"  python3 -m unittest discover -s tests -p 'test_{script}'")
    files = study.lean_files
    if files:
        print("\nLean files cited in the note")
        for file in files:
            print(f"  {file}    import {module_name(file)}")
    else:
        print("\nThe note names no matching Lean file. See Rule30/README.md.")


def topic_index(topic, title, items):
    start = START_HERE.get(topic, "overview")
    first = next((s for s in items if s.folder == start), items[0])
    table = [
        f"# {title}", "",
        "[All topics](../README.md) · [Lean proofs](../../Rule30/README.md) · "
        "[Build guide](../../guide/build.md)", "",
        f"**First study** [{first.public_title}]({first.folder}/README.md)", "",
        "The Lean link opens the first file the note cites. To list all cited files,",
        "Python imports and matching tests, look up a study ID, folder or script name.", "",
        "```sh", f"python3 -m research.catalog --find {first.key}", "```", "",
        "| Study | Scripts | Lean files |", "| --- | --- | --- |",
    ]
    for item in items:
        scripts = " · ".join(f"[{s}]({item.folder}/{s})" for s in item.scripts)
        heading = item.public_title.replace("|", r"\|")
        lean = "—"
        files = item.lean_files
        if files:
            label = "Open" if len(files) == 1 else f"1 of {len(files)}"
            lean = f'[{label}](../../{files[0].as_posix()} "{module_name(files[0])}")'
        table.append(f"| [{heading}]({item.folder}/README.md) | {scripts or '—'} | {lean} |")
    return "\n".join(table) + "\n"


def indexes():
    topics = defaultdict(list)
    for study in studies():
        topics[study.topic].append(study)

    rows = ["## Topics", "", " · ".join(
        f"[{name}](#{name.lower().replace(' ', '-')})" for name in SECTIONS
    )]
    for section, titles in SECTIONS.items():
        rows.extend(["", f"### {section}", "", "| Topic | Studies | Scripts |", "| --- | ---: | ---: |"])
        for topic, title in titles.items():
            items = topics.pop(topic)
            scripts = sum(len(s.scripts) for s in items)
            rows.append(f"| [{title}]({topic}/README.md) | {len(items)} | {scripts} |")
            yield ROOT / topic / "README.md", topic_index(topic, title, items)
    if topics:
        raise ValueError("Add topic titles to SECTIONS for " + ", ".join(sorted(topics)))
    home = ROOT / "README.md"
    intro = home.read_text(encoding="utf8").split("\n## Topics\n")[0].rstrip()
    yield home, intro + "\n\n" + "\n".join(rows) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--find", metavar="NAME", help="Look up a study ID, folder, script or Lean module")
    mode.add_argument("--check", action="store_true", help="Verify the generated indexes without writing")
    args = parser.parse_args()
    if args.find is not None:
        find(args.find)
    else:
        for path, text in indexes():
            if path.exists() and path.read_text(encoding="utf8") == text:
                continue
            if args.check:
                raise SystemExit(f"Run python3 -m research.catalog to update {path.relative_to(REPO_ROOT)}")
            path.write_text(text, encoding="utf8")
