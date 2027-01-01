"""Run with lake env python3 checks/verify.py after lake build Solution."""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess

os.chdir(Path(__file__).resolve().parents[1])
os.environ["LEAN_NUM_THREADS"] = "1"
lib = "Overgroups"
definitions = [lib + "." + d for d in (
    "Tracey", "TransitiveOn", "RigidOver", "Relative", "ComplementClassBound", "FaithfulH1Bound", "NonabelianGeneration",
    "CriticalCrowns", "SimpleSizes", "CrownGeneration", "Crown", "Monolith", "GeneratedBy"
)]
claims = [lib + "." + t for t in (
    "at_stabilizer", "rigid_complement_count", "rigid_generators", "tracey_solvable",
    "minimal_prime_power", "tracey_prime_power", "tracey_prime_power_degree", "tracey_of_obstructions",
    "complement_classes_of_h1", "tracey_of_h1", "crown_step", "prime_budget", "crown_length",
    "numerical_of_cube", "nonabelian_of_crowns", "tracey_of_crowns"
)] + ["TraceyGenerators." + t for t in ("solvable", "prime_power", "conditional", "conditional_h1",
    "solvable_rank", "prime_power_rank", "rank_of_crowns")] + ["IntervalBounds." + t for t in (
    "printed", "solvable", "four_primes", "sharp_examples", "general_of_tracey"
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
print("Tracey in full is conditional. rank_of_crowns requires four external inputs.")
