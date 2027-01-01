#!/usr/bin/env python3
"""Check the published index, then build each selected Lake package in isolation."""
import argparse
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
PERMITTED = {"propext", "Classical.choice", "Quot.sound"}


def check(condition, message):
    if not condition:
        raise SystemExit(message)


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()


def check_index(history):
    entries = read(ROOT / "catalog.json")["projects"]
    ids = set()
    slugs = set()
    for item in entries:
        key, slug = item["id"], item["slug"]
        check(re.fullmatch(r"M\d{4}", key) and key not in ids, f"Invalid or duplicate ID {key}")
        check(re.fullmatch(r"[a-z0-9-]+", slug) and slug not in slugs, f"Invalid or duplicate slug {slug}")
        ids.add(key)
        slugs.add(slug)
        folder = ROOT / "projects" / slug
        config = read(folder / "comparator.json")
        check(item["theorems"] and config["theorem_names"] == item["theorems"], f"{key}: theorem list differs")
        check(set(config["permitted_axioms"]) == PERMITTED, f"{key}: unexpected axioms")
        for file in ["README.md", "formalization.yaml", "lake-manifest.json", "lean-toolchain",
                     "Challenge.lean", "Solution.lean", "LICENSE", item.get("paper", "README.md")]:
            check((folder / file).is_file(), f"{key}: missing {file}")
        if "companion_paper" in item:
            check((folder / item["companion_paper"]).is_file(), f"{key}: missing companion paper")
        path = ROOT / "verification" / f"{key}.json"
        if path.exists() or "palomar_run" in item:
            report = read(path)
            check(report["status"] == "pass" and not report["errors"], f"{key}: verification status")
            check(report["source"]["commit"] == item["source_commit"], f"{key}: source mismatch")
            check(report["workflow_url"] == item["palomar_run"], f"{key}: run mismatch")
        if history and "source_commit" in item:
            sha = item["source_commit"]
            check(re.fullmatch("[0-9a-f]{40}", sha), f"{key}: invalid source hash")
            prefix = item.get("source_path", "")
            check(prefix in ("", f"projects/{slug}"), f"{key}: unexpected source path")
            original = f"{sha}:{prefix}" if prefix else f"{sha}^{{tree}}"
            git("merge-base", "--is-ancestor", sha, "HEAD")
            check(git("rev-parse", original) == git("rev-parse", f"HEAD:projects/{slug}"),
                  f"{key}: archived project differs from verified tree")
        print(key, item["title"], flush=True)
    check(slugs == {p.name for p in (ROOT / 'projects').iterdir() if p.is_dir()},
          "Every project must have an index entry")
    return entries


def verify(item, fetch, replay):
    folder = ROOT / "projects" / item["slug"]

    def run(*args, **kwargs):
        return subprocess.run(args, cwd=folder, text=True, check=True, **kwargs)

    if fetch:
        run("lake", "exe", "cache", "get")
    run("lake", "build", "Challenge", "Solution")
    source = "import Solution\n" + "".join(f"#print axioms {t}\n" for t in item["theorems"])
    text = run("lake", "env", "lean", "--stdin", input=source, stdout=subprocess.PIPE).stdout
    print(text, end="", flush=True)
    for name in item["theorems"]:
        match = re.search("'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", text)
        check(match and set(match[1].split(", ")) <= PERMITTED, f"Axiom check failed for {name}")
    if replay:
        # Challenge uses deliberate placeholders and is not a dependency of Solution.
        modules = [p for p in sorted(folder.rglob("*.lean"))
                   if ".lake" not in p.relative_to(folder).parts and
                   p.name not in ("Challenge.lean", "lakefile.lean")]
        for p in modules:
            mod = ".".join(p.relative_to(folder).with_suffix("").parts)
            run("lake", "env", "leanchecker", "-v", mod)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", nargs="?", help="Catalog ID or directory name. Defaults to all.")
    parser.add_argument("--index-only", action="store_true", help="Check metadata without Lean.")
    parser.add_argument("--fetch", action="store_true", help="Download each project's Mathlib cache.")
    parser.add_argument("--replay", action="store_true", help="Replay the local proof modules.")
    parser.add_argument("--history", action="store_true", help="Compare committed projects to the original Git trees. Requires a full clone.")
    args = parser.parse_args()
    projects = check_index(args.history)
    selected = [p for p in projects if args.project in (None, p["id"], p["slug"])]
    check(selected, f"Unknown project {args.project!r}")
    if not args.index_only:
        for p in selected:
            verify(p, args.fetch, args.replay)


if __name__ == "__main__":
    main()
