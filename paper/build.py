"""Build the book PDF from the same TeX archive readers can download."""

from __future__ import annotations

import gzip
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
BOOK = HERE / "book"
DOCS = HERE.parent / "docs"
ARCHIVE = "rule30-book-source.tar.gz"
PDF = "rule30-computer.pdf"


def source_archive(work: Path) -> Path:
    """Freeze the diagrams so the downloadable package needs only pdfLaTeX."""
    source = work / "source"
    for path in BOOK.rglob("*.tex"):
        target = source / path.relative_to(BOOK)
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(path, target)
    diagrams = source / "figures"
    diagrams.mkdir()
    for name in ("traces.mjs", "atlas.mjs"):
        subprocess.run(["node", str(BOOK / name), str(diagrams)], check=True, cwd=HERE.parent)
    archive = work / ARCHIVE
    with archive.open("wb") as raw, gzip.GzipFile(filename="", fileobj=raw, mode="wb", mtime=0) as zipped:
        with tarfile.open(fileobj=zipped, mode="w", format=tarfile.USTAR_FORMAT) as output:
            for path in sorted(source.rglob("*.tex")):
                entry = tarfile.TarInfo(path.relative_to(source).as_posix())
                entry.size = path.stat().st_size
                entry.mode = 0o644
                with path.open("rb") as src:
                    output.addfile(entry, src)
    return archive


def typeset(archive: Path, work: Path) -> Path:
    """Use an empty directory, relative file names and no repository search paths."""
    work.mkdir()
    # Only the archive created above is used here.
    with tarfile.open(archive, "r:gz") as items:
        for item in items:
            dest = work / item.name
            if not item.isfile() or dest.suffix != ".tex" or not dest.resolve().is_relative_to(work.resolve()):
                raise ValueError(f"Unexpected file in {archive.name}: {item.name}")
            dest.parent.mkdir(parents=True, exist_ok=True)
            with items.extractfile(item) as src, dest.open("wb") as dst:
                shutil.copyfileobj(src, dst)
    env = os.environ.copy()
    env.pop("TEXINPUTS", None)
    env.pop("TEXMFOUTPUT", None)
    env.setdefault("SOURCE_DATE_EPOCH", "1797465600")
    for count in range(1, 4):
        print(f"pdfLaTeX pass {count} of 3", flush=True)
        run = subprocess.run(
            ["pdflatex", "-halt-on-error", "-file-line-error", "-interaction=nonstopmode",
             "-no-shell-escape", "main.tex"],
            cwd=work, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            text=True, errors="replace",
        )
        if run.returncode:
            raise SystemExit("\n".join(run.stdout.splitlines()[-30:]))
    issues = re.findall(r"^(?:Overfull |.*Warning:|Missing character:).*", run.stdout, re.M)
    if issues:
        raise SystemExit("\n".join(issues))
    return work / "main.pdf"


def main():
    with tempfile.TemporaryDirectory(prefix="rule30-book-") as tmp:
        work = Path(tmp)
        archive = source_archive(work)
        pdf = typeset(archive, work / "typeset")
        for source, name in ((archive, ARCHIVE), (pdf, PDF)):
            shutil.copyfile(source, DOCS / name)
            print(f"Wrote docs/{name} ({source.stat().st_size:,} bytes)")


if __name__ == "__main__":
    main()
