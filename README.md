# Product definition language

The product definition language (PDL) describes what a product does as sets, state machines, and formulas: its business rules, permissions, workflows, and screens.
The compiler reports the holes in a module, such as a state with no way out or a case that no rule covers, and writes a Markdown document from a module that has none.

## Installation

```sh
uv tool install git+ssh://git@github.com/kuroneko0441/product-definition-language           # the latest commit
uv tool install git+ssh://git@github.com/kuroneko0441/product-definition-language@v0.17.0   # the release v0.17.0
```

[CHANGELOG.md](CHANGELOG.md) lists the changes of each release.

## Usage

```sh
pdl build door.pdl                  # writes build/door.md
pdl build door.pdl --draft          # writes a draft when the module has holes
pdl build door.pdl --language en --output out
pdl build pdl/                      # builds every module and design file in a directory
pdl build pdl/ --require poc        # builds every module that has no contradiction
pdl check pdl/ --format json        # prints the findings as JSON and writes nothing
pdl consistency pdl/                # compares the modules of one product definition
pdl scenarios pdl/                  # lists event sequences that test every clause and refusal
pdl scenarios pdl/ --output scenarios.json   # writes the scenarios as a snapshot for an app to replay
pdl scenarios pdl/ --check scenarios.json    # fails when the snapshot differs from the product definition
pdl diff pdl/ --base HEAD           # reports what changed since a git revision, with incompatible stored texts
pdl stored pdl/ --output stored.json     # writes the stored texts as a snapshot for an app
pdl stored pdl/ --check stored.json      # fails when the snapshot differs from the product definition
pdl reference                       # prints the language reference of this release
pdl --version
```

`build` and `check` exit with a nonzero status when a module has a hole or cannot be read.
A design file lists the screens of a product definition and links each one to what the modules in its directory define.
A module reaches one of the levels `poc`, `logical`, `usable`, and `confirmed`, and `--require` sets the level that a module must reach, which is `usable` unless given.
In JSON output, each finding has a `key` that stays the same when its wording or line changes, the `subject` names it concerns, the `level` it bounds, and a `witness` with the counterexample values and event path when it has one.
The `steps` of a witness name the actors and parameter values of each event, and `narrative` retells the counterexample in the labels of the `text` block, which the text output and a draft also show under the finding.
The generated sentences are Korean unless `--language en` is given.
A module in the earlier keyword syntax must first be rewritten with `pdl convert` from `v0.2.1`.

## Example

```
module door

actor Guard
Door : {Closed, Open} init Closed cyclic

Door.Unlock @Guard {
    Door = Closed => Door' = Open
    else reject
}
Door.Lock @Guard {
    Door = Open => Door' = Closed
    else reject
}

text {
    module "문"
    Guard "경비원"
    Door "문"
    Door.Closed "닫힘"
    Door.Open "열림"
    Door.Unlock "열기"
    Door.Lock "잠그기"
}
```

Each folder under `src/tests/cases` holds a larger module with the document and the findings the compiler produces from it.

## Development

The checker uses the Z3 solver, so a clone needs the `z3-solver` package.
In a clone, `python3 -m pdl` runs the compiler from the `src` directory, and the tests run from there too:

```sh
pyright
cd src
python3 -m unittest discover -s tests -t .
PDL_UPDATE_CASES=1 python3 -m unittest tests.test_cases   # rewrites the stored case outputs
```
