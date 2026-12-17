# Native search tools

Build from the repository root with GNU Make and a C++ compiler. Some
searches also use OpenMP. The [build guide](../guide/build.md) explains
the supported CPU features and how to select a backend.

```sh
make fast pass_fast
python3 -m research pass_search --help
```

The Makefile reads the sources and headers here and places executables
in the repository root, where the research scripts look for them.
Run `make all` to build the standard set. Study-specific programs are
compiled by their companion scripts or by the commands in the corresponding
[research notes](../research/README.md).

* [Search examples](../guide/search.md) cover the native kernels and the
  Python reference implementations.
* [Independent replay programs](../tests/) check selected results.
* [Recorded results](../results/) include outputs used in regression tests.
