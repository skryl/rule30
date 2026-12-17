"""Build the Markdown topic indexes from the notes and scripts in this checkout."""

import argparse
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path
import re

from research import REPO_ROOT

ROOT = REPO_ROOT / "research"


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


def topic_title(name):
    return name.replace("_", " ").title()


def indexes():
    topics = defaultdict(list)
    for study in studies():
        topics[study.topic].append(study)

    rows = ["## Topics", "", "| Topic | Folders | Scripts |", "| --- | ---: | ---: |"]
    for topic, items in sorted(topics.items()):
        title = topic_title(topic)
        scripts = sum(len(s.scripts) for s in items)
        rows.append(f"| [{title}]({topic}/README.md) | {len(items)} | {scripts} |")
        table = [f"# {title}", "", "[All topics](../README.md) · [Build guide](../../guide/build.md)",
                 "", "| Notes | Scripts |", "| --- | --- |"]
        for item in items:
            links = [f"[{script}]({item.folder}/{script})" for script in item.scripts]
            heading = item.title.replace("|", r"\|")
            table.append(f"| [{heading}]({item.folder}/README.md) | {' · '.join(links) or '—'} |")
        yield ROOT / topic / "README.md", "\n".join(table) + "\n"
    home = ROOT / "README.md"
    intro = home.read_text(encoding="utf8").split("\n## Topics\n")[0].rstrip()
    yield home, intro + "\n\n" + "\n".join(rows) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    check = parser.parse_args().check
    for path, text in indexes():
        if path.exists() and path.read_text(encoding="utf8") == text:
            continue
        if check:
            raise SystemExit(f"Run python3 -m research.catalog to update {path.relative_to(REPO_ROOT)}")
        path.write_text(text, encoding="utf8")
