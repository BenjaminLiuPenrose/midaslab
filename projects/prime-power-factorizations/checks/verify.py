"""Run with lake env python3 checks/verify.py after building the solution."""
import os
from pathlib import Path
import re
import subprocess

os.chdir(Path(__file__).resolve().parents[1])
os.environ["LEAN_NUM_THREADS"] = "1"
theorems = ["Factorizations." + name for name in ("maximum", "equality", "embedding")]
allowed = {"propext", "Classical.choice", "Quot.sound"}
query = (
    "import Solution\n#print Factorizations.Pairs\n#print Factorizations.count\n"
    "#print Factorizations.Model\n" +
    "".join(f"#check {t}\n#print axioms {t}\n" for t in theorems)
)
text = subprocess.check_output(["lean", "--stdin"], text=True, input=query)
print(text, end="", flush=True)
for theorem in theorems:
    match = re.search("'" + re.escape(theorem) + r"' depends on axioms:\s*\[([^\]]*)\]", text)
    if not match or not set(match.group(1).split(", ")) <= allowed:
        raise SystemExit(f"Failed axiom audit for {theorem}")
modules = ["FactorProof." + file.stem for file in sorted(Path("FactorProof").glob("*.lean"))]
for name in modules + ["Solution"]:
    result = subprocess.run(["leanchecker", "-v", name], text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    print(result.stdout, end="", flush=True)
    if result.returncode or f"replaying {name}" not in result.stdout.splitlines():
        raise SystemExit(f"Kernel replay failed for {name}")
print(f"Passed all {len(theorems)} axiom audits and {len(modules)+1} solution module replays.")
