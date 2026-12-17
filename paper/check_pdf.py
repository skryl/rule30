"""Check the book, its public source package and its navigation without a network."""

from __future__ import annotations

import argparse
from functools import lru_cache
import json
from pathlib import Path
import re
import subprocess
import tarfile
from urllib.parse import unquote, urlparse

import pymupdf

from build import ARCHIVE, BOOK, DOCS, PDF

ROOT = DOCS.parent
PUBLISHED = f"https://rule30.computer/{PDF}"


def check_archive() -> set[str]:
    """All inputs should come from the archive, including generated diagrams."""
    source = {path.relative_to(BOOK).as_posix(): path.read_bytes() for path in BOOK.rglob("*.tex")}
    with tarfile.open(DOCS / ARCHIVE, "r:gz") as archive:
        names = archive.getnames()
        assert len(set(names)) == len(names), "Duplicate files in the TeX archive"
        for item in archive:
            path = Path(item.name)
            assert item.isfile() and not path.is_absolute() and ".." not in path.parts, path
            assert path.suffix == ".tex" and item.size, path
        for name, data in source.items():
            assert archive.extractfile(name).read() == data, f"Rebuild the archive for {name}"
        atlas = archive.extractfile("figures/atlas-pages.tex").read().decode()
        index = archive.extractfile("figures/atlas-index.tex").read().decode()

    text = b"\n".join(source.values()).decode()
    inputs = set(re.findall(r"\\(?:raw)?input(?:\{|\s+)([\w./-]+\.tex)", text))
    assert set(names) == inputs | {"main.tex"}, "Missing or unused TeX source"
    studies = re.findall(r"\\study\{([^}]+)\}\{.+?\}\{(.+)\}", text)
    listed = re.findall(r"\\liststudy\{([^}]+)\}\{(.+)\}", text)
    assert sorted(studies) == sorted(listed), "Chapter contents differ from study headings"
    assert len({key for key, _ in studies}) == len(studies), "Duplicate study ID"

    terms = re.findall(r"\\termcard\{([^}]+)\}\{(.+?)\}\{", atlas)
    labels = re.findall(r"\\locator\{atlas-[^}]+\}\{(.+)\}", index)
    assert len(dict(terms)) == len(terms) == 208
    assert sorted(labels) == sorted(dict(terms).values()), "Check the alphabetical index"
    print(f"Source archive contains {len(names)} files, including {len(names) - len(source)} generated files")
    return set(dict(terms))


@lru_cache(maxsize=None)
def files_at(revision: str) -> set[str]:
    assert re.fullmatch("[a-f0-9]{40}", revision), revision
    return set(subprocess.check_output(
        ["git", "ls-tree", "-r", "--name-only", revision], cwd=ROOT, text=True
    ).splitlines())


def check_github(path: str, sources: set[tuple[str, str]]) -> None:
    if path in ("/skryl", "/skryl/rule30"):
        return
    match = re.fullmatch(r"/skryl/rule30/(tree|blob)/([^/]+)(?:/(.+))?", unquote(path))
    assert match, path
    kind, revision, name = match.groups()
    if revision == "main":
        assert name and (ROOT / name).exists(), path
        assert (ROOT / name).is_file() == (kind == "blob"), path
    elif kind == "blob":
        assert name in files_at(revision), path
        sources.add((revision, name))
    else:
        assert name is None and files_at(revision), path


def check_book(pdf: pymupdf.Document, terms: set[str]) -> dict[str, list[int]]:
    assert pdf.metadata["title"] == "Programming Rule 30"
    assert pdf.metadata["author"] == "Aleksey Skryl + Astra 6.3"
    outline = pdf.get_toc()
    assert [page for _, _, page in outline] == list(range(1, len(pdf) + 1)), \
        "Look for a missing bookmark or a study that overflowed its page"
    parts = [(title, page) for level, title, page in outline if level == 1 and re.match(r"[IV]+\.", title)]
    assert [title for title, _ in parts] == [
        "I. Machines", "II. Circuits", "III. Structures", "IV. Universality approaches",
    ]
    chapters = {int(title.split(".")[0]): page for level, title, page in outline
                if level == 2 and re.match(r"\d+\.", title)}
    assert list(chapters) == list(range(1, 22))
    index = (ROOT / "README.md").read_text()
    for part, page in parts:
        assert f"[{part}]({PUBLISHED}#page={page})" in index, part
    labels = {title: page for _, title, page in outline}
    front = labels["Contents"]
    charts = {page for _, title, page in outline if title.startswith("Index from ")}
    destinations = {labels["Reading the diagrams"], min(charts), labels["Reproducing the results"],
                    labels["References and further reading"], *chapters.values(), *(p for _, p in parts)}
    links = {n: page.get_links() for n, page in enumerate(pdf, 1)}
    targets = {n: {l["page"] + 1 for l in group if "page" in l} for n, group in links.items()}
    assert destinations <= targets[front], "Incomplete table of contents"

    sources, atlas = set(), set()
    demos: dict[str, list[int]] = {}
    studies = 0
    for level, title, n in outline:
        body = pdf[n - 1].get_text()
        assert "??" not in body and "\ufffd" not in body, (n, title)
        assert front in targets[n] and all(1 <= dest <= len(pdf) for dest in targets[n]), n
        if n > 1:
            assert f"{n} / {len(pdf)}" in body, n
        study = re.match(r"(\d+)\.\d+ ", title)
        if study:
            studies += 1
            assert n in targets[chapters[int(study[1])]], f"Unlisted study on p. {n}"
            assert body.count("Sources") >= 2, f"No source line on p. {n}"
        for link in links[n]:
            if "page" in link:
                continue
            url = urlparse(link["uri"])
            assert url.scheme == "https", (n, url)
            if url.netloc == "github.com":
                check_github(url.path, sources)
            elif url.netloc == "rule30.computer":
                assert (DOCS / url.path.lstrip("/")).exists(), (n, url)
                if url.fragment:
                    demos.setdefault(url.fragment, []).append(n)
                if chapters[13] < n < min(charts) and url.fragment.startswith("structures?term="):
                    atlas.add(url.fragment.split("=", 1)[1])
    assert atlas == terms, "Printed specimens and website links differ"
    assert set(range(chapters[13] + 1, min(charts))) == {
        dest for n in charts for dest in targets[n] if chapters[13] < dest < min(charts)
    }, "A field guide page is missing from the index"
    assert studies == sum(p.read_text().count(r"\study{") for p in BOOK.rglob("*.tex"))
    print(f"{len(pdf)} pages, {len(parts)} parts, {len(chapters)} chapters, {studies} studies, "
          f"{len(atlas)} specimens, {len(sources)} pinned files and {len(demos)} laboratory links", flush=True)
    return demos


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization so assertions are enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--browser", action="store_true", help="Open the example links in local Chromium")
    args = parser.parse_args()
    with pymupdf.open(DOCS / PDF) as document:
        links = check_book(document, check_archive())
    if args.browser:
        subprocess.run(["node", "tests/site/book_links.cjs"], input=json.dumps(links),
                       text=True, cwd=ROOT, check=True)
