"""Optional offline checks for the published paper. Requires PyMuPDF and git."""

from pathlib import Path
import re
import subprocess
from urllib.parse import unquote, urlparse

import pymupdf

root = Path(__file__).resolve().parents[1]
paper = root / "paper"
rev = re.search(r"\\newcommand{\\rev}{([a-f0-9]{40})}", (paper / "computer.tex").read_text())[1]
files = set(subprocess.check_output(
    ["git", "ls-tree", "-r", "--name-only", rev], cwd=root, text=True
).splitlines())
pdf = pymupdf.open(root / "docs" / "rule30-computer.pdf")
chapters = [page for level, _, page in pdf.get_toc() if level == 2]
assert chapters == list(range(2, len(pdf) + 1)), "An extra page or a missing chapter"
guide = {link["page"] for idx in (2, 3) for link in pdf[idx].get_links() if "page" in link}
assert guide == set(range(1, len(pdf))), "Check the links on the reading guide"

# Keep the short index and the PDF outline in sync as chapters are added.
index = (root / "README.md").read_text()
guides = re.findall(
    r"^\| \[([IVX]+\. [^\]]+)\]\((guide/\w+\.md)\) .*?\| "
    r"\[(\d+)\]\(https://rule30\.computer/rule30-computer\.pdf#page=(\d+)\) \|$",
    index, re.M,
)
parts = [(title, str(n)) for level, title, n in pdf.get_toc() if level == 1 and n != 1]
assert [(title, n) for title, _, _, n in guides] == parts, "README chapter index"
for title, name, label, n in guides:
    text = (root / name).read_text()
    assert label == n and text.startswith(f"# {title}\n"), name
    assert f"[Paper, p. {n}](https://rule30.computer/rule30-computer.pdf#page={n})" in text, name

sources, demos = set(), set()
for n, page in enumerate(pdf, start=1):
    text = page.get_text()
    assert "??" not in text and "\ufffd" not in text, n
    assert f"{n} / {len(pdf)}" in text and "Verify" in text, n
    assert any(link.get("page") == 2 for link in page.get_links()), n
    for link in page.get_links():
        if "page" in link:
            assert 0 <= link["page"] < len(pdf), (n, link)
            continue
        url = urlparse(link["uri"])
        assert url.scheme == "https", (n, url)
        if url.netloc == "github.com":
            project, kind, revision, *rest = unquote(url.path).split("/", 5)[2:]
            assert project == "rule30" and kind in ("tree", "blob"), (n, url)
            if kind == "tree":
                assert revision == rev
                continue
            name = rest[0]
            if name == "paper/README.md" and revision == "main":
                continue
            assert revision == rev and name in files, (n, name)
            sources.add(name)
        elif url.netloc == "rule30.computer":
            assert (root / "docs" / url.path.lstrip("/")).exists(), (n, url)
            if url.fragment:
                demos.add(url.fragment)

print(f"{len(pdf)} pages, {len(chapters)} chapters, {len(sources)} pinned files, "
      f"{len(demos)} lab links")
# The short paper is independent of the long paper's layout and revision.
# Require each public link to a Lean declaration to work at the cited commit.
preprint = paper / "proof.tex"
short = pymupdf.open(root / "docs" / "rule30-proof.pdf")
short_source = preprint.read_text()
short_rev = re.search(r"\\newcommand{\\revision}{([a-f0-9]{40})}", short_source)[1]
assert short.metadata["title"] == "Universality in Rule 30"
assert short.metadata["author"] == "Aleksey Skryl + Astra 6.3"
assert len(short) == 6 and "Limits on local halt signals" in short[-1].get_text()
expected = {(name, int(line)) for name, line in
            re.findall(r"\\lean{(\w+)}{(\d+)}", short_source)}
actual = set()
external = set()
for page in short:
    assert "??" not in page.get_text() and "\ufffd" not in page.get_text()
    for link in page.get_links():
        if "page" in link:
            assert 0 <= link["page"] < len(short)
            continue
        url = unquote(link["uri"])
        assert url.startswith("https://"), url
        if "github.com/skryl/rule30/blob/" not in url:
            external.add(url)
            continue
        match = re.fullmatch(
            rf"https://github\.com/skryl/rule30/blob/{short_rev}/Rule30/(\w+)\.lean#L(\d+)", url)
        assert match, url
        name, line = match.groups()
        actual.add((name, int(line)))
assert actual == expected and len(actual) > 20, expected ^ actual
for name, line in actual:
    source = subprocess.check_output(
        ["git", "show", f"{short_rev}:Rule30/{name}.lean"], cwd=root, text=True)
    statement = source.splitlines()[line-1].strip()
    assert re.match(r"(?:theorem|def|inductive|abbrev) ", statement), (name, line, statement)
assert "https://github.com/skryl" in external
assert f"https://github.com/skryl/rule30/tree/{short_rev}" in external
assert "https://arxiv.org/abs/0906.3248" in external
assert "https://rule30.computer/rule30-proof.pdf" in index
print(f"{len(short)} preprint pages, {len(actual)} linked Lean declarations at {short_rev[:12]}")
