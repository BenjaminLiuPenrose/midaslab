# Adding a result

New work can go directly into this collection. Each project is an independent Lake package. The catalog supplies the list of projects for CI.

1. **State the contribution.** Give the original question, a primary source and the precise theorem proved. Distinguish a solution from a special case, an independent formalization or a written extension. Record the date and limits of any priority search, previous solutions, contributors and automation used.
2. **Prepare the proof.** Add a directory under `projects/` with a stable lowercase slug. Follow the layout of [M0001](projects/erdos-1151-chebyshev-nodes) for the two Lean modules, comparator configuration, formalization metadata, license, README, pinned toolchain and Lake files. Keep the statement template independent of the proof. Include a paper and its source when available.
3. **Index the project.** Choose the next unused `M` number in [catalog.json](catalog.json) and add a row to the [README](README.md). List the exact theorem names in comparator order. Omit `paper` if there is no PDF. For new work, omit `source_commit`, `source_path` and `palomar_run` until there is a verified source to cite.
4. **Verify before release.** Run `python3 tools/verify.py --index-only --history` and `python3 tools/verify.py M0003 --fetch --replay`, replacing the example ID. Check that the mathematical definitions and quantifiers match the cited question. Keep local build products and private review data out of Git.

## Recording external checks

The original imports use a source commit whose root tree matches the project directory. For a public verification of a project created here, record the submitted commit in `source_commit` and its package directory in `source_path`, for example `projects/example`. This lets CI compare the current files with exactly what was checked.

For a successful Palomar run, add the public workflow URL as `palomar_run` and a summary in `verification/<ID>.json` following [M0002](verification/M0002.json). Keep the SHA-256 digest of the original report. Record any permanent registration separately once a public versioned entry exists.
