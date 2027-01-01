"""Run with lake env python3 checks/verify.py after lake build Solution."""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess

os.chdir(Path(__file__).resolve().parents[1])
os.environ["LEAN_NUM_THREADS"] = "1"
lib = "CsdProof"
definitions = ["Csd.sd", "Csd.csd"]
claims = ["Csd.Family." + t for t in (
    "counts", "decode_injective", "decode_surjective", "graph_cyclic", "full_cyclic",
    "classify_perm", "classify_cyclic", "tally", "size", "statistics", "formula", "non_nilpotent", "approximate"
)] + ["Csd." + t for t in (
    "counts", "witness_size", "exact_counts", "degrees", "answer", "at96", "family", "dense_common"
)]
modules = [lib + "." + f.stem for f in sorted(Path(lib).glob("*.lean"))] + ["Solution"]
for module in modules:
    source = Path(*module.split(".")).with_suffix(".lean").read_text()
    if re.search(r"\b(sorry|admit|native_decide|axiom|unsafe)\b", source):
        raise SystemExit(f"Review {module} before replay")
print(subprocess.check_output(["lean", "--version"], text=True), flush=True)
subprocess.run(["lean", "--stdin"], input=Path("checks/endpoints.lean.in").read_text(),
               text=True, check=True)
print("Direct statements compiled.", flush=True)
audit = ("import Solution\n" + "".join(f"#print {d}\n" for d in definitions) +
         "".join(f"#check {t}\n#print axioms {t}\n" for t in claims))
text = subprocess.check_output(["lean", "--stdin"], text=True, input=audit)
print(text, end="", flush=True)
for t in claims:
    match = re.search("'" + re.escape(t) + r"' depends on axioms:\s*\[([^\]]*)\]", text)
    if "'" + t + "' does not depend on any axioms" in text:
        continue
    if not match or not set(match.group(1).split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit(f"Axiom check failed for {t}")


def replay(module):
    result = subprocess.run(["leanchecker", "-v", module], text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    if result.returncode or f"replaying {module}" not in result.stdout.splitlines():
        raise SystemExit(f"Replay failed for {module}\n{result.stdout}")
    return result.stdout


with ThreadPoolExecutor(max_workers=3) as pool:
    for msg in pool.map(replay, modules):
        print(msg, end="", flush=True)
print(f"Passed {len(claims)} axiom checks and {len(modules)} kernel replays.")
