# Programming Rule 30

Aleksey Skryl and Astra 6.3

[Read the book](https://rule30.computer/rule30-computer.pdf) ·
[Download the TeX source](https://rule30.computer/rule30-book-source.tar.gz) ·
[Run the examples](https://rule30.computer/) · [Browse the guides](../guide/README.md)

The book follows a question from a single gate to a whole program.
Which part of a calculation takes place in the cells? A returning bit, a
queue reconstructed by a reader and an alarm observed at a fixed site give
different kinds of evidence. [Chapter 19](book/universality/19-routes.tex)
compares the approaches. Whether Rule 30 can perform universal computation
remains open.

Chapter 21 follows [the reuse of computed data](book/universality/active-programs.tex)
on pages 323–328. The [input models on pages 329–331](book/universality/compact-inputs.tex)
explain how the size of a description changes the cost of prediction.

## Find a chapter

| Part | Chapters | Contents |
| --- | --- | --- |
| [Machines](book/machines/) | 1–3 | A two-bit computer, ternary registers, cyclic tag systems and two counters |
| [Circuits](book/circuits/) | 4–12 | Gates, physical feedback, memory, addresses, timing, arithmetic, growth and scans |
| [Structures](book/structures/) | 13–18 | An illustrated dictionary of 208 structures, growing words, alarms, receivers and clock signals |
| [Universality approaches](book/universality/) | 19–21 | Six approaches, a halting reduction with an external verifier, a control experiment and limits on local alarms |

The [contents](book/contents.tex) list the chapters. Each part has an
overview, numbered chapter files and an `openings` folder for the introductory
examples. A study usually fits on one page. Its **Sources** line leads to
the proof, replay or simulator that supports the example. The
[appendix](book/back.tex) explains how to check a claim and lists the references.

## Typeset the downloaded edition

The [source archive](../docs/rule30-book-source.tar.gz) contains
[main.tex](book/main.tex), the complete text and all the generated figures.
Extract it into an empty directory. Run these commands there with a current
TeX Live installation including pdfLaTeX, TikZ, Latin Modern, Charter,
the Helvetica-compatible fonts, `microtype`, `ragged2e` and `bookmark`.

```sh
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

Open `main.pdf`. The later passes resolve page numbers, cross-references and
the PDF outline. No repository checkout, network access or figure generator
is needed to typeset this edition.

## Rebuild from the repository

Use Python 3.10 or later, Node.js 20 or later and the TeX packages above.
From the repository root, run the following command.

```sh
make book
```

The [builder](build.py) runs two generators and bundles the result with
the TeX sources. It extracts the archive in a fresh directory, runs pdfLaTeX
three times and checks for typesetting errors, missing characters and
unresolved references. Only after a successful build does it replace the
[published PDF](../docs/rule30-computer.pdf) and
[archive](../docs/rule30-book-source.tar.gz). The older `make whitepaper`
command invokes the same build.

- [traces.mjs](book/traces.mjs) checks program output, diagrams and
  measurements against the simulator. Examples include the opcode table,
  moving registers, arithmetic, the four-cell Rule 110 ring and detectors.
- [atlas.mjs](book/atlas.mjs) renders the [structure dictionary](../guide/structures.md)
  and alphabetical index from the site's seeds. It checks each visible
  interior update against its three predecessors. A cropped edge can depend
  on a neighbor outside the picture.

## Check an edition before publishing

The optional [PDF checker](check_pdf.py) needs PyMuPDF and local Git history
containing the cited revisions. Run it in a Python virtual environment.

```sh
python3 -m pip install pymupdf
make book-check
```

The checker compares the archived TeX with the working tree, checks every
page bookmark and internal destination, and compares the index, field guide
and chapter links. It verifies cited Git paths at their recorded revisions
and checks the book links in the [project overview](../README.md).
It runs offline.

To check the live examples linked from this edition, install the same
Playwright and Chromium dependencies as the [site tests](../tests/README.md#simulator-and-browser)
and run `make book-browser`. The [browser check](../tests/site/book_links.cjs)
extracts each distinct link from the PDF and opens it on a local copy of the
site. It checks the selected machine, circuit, tick and structure when the
link specifies them. A failure reports the original PDF page and destination.

For a new edition, edit the [chapter order](book/chapters.tex) and
[contents](book/contents.tex) together. Keep existing study IDs stable so
references still reach the right page. If pagination changes, update the
page links in the project overview and [reading guides](../guide/README.md).
The [style file](book/style.tex) pins evidence to a Git revision. Some cited
files have since moved into the [research directory](../research/README.md).

The [site scripts](../scripts/README.md) cover recording the demonstration,
generating browser data and packaging the offline laboratory.
