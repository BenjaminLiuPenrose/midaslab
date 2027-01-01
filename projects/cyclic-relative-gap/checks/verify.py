"""Run with lake env python3 checks/verify.py after lake build Solution."""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess

os.chdir(Path(__file__).resolve().parents[1])
os.environ["LEAN_NUM_THREADS"] = "1"
lib = "GapProof"
definitions = ["Gap.csd", "Gap.Perm", "Gap.Good", "Gap.AllGood", "Gap.D"]
claims = [
    "Gap.perm_down",
    "Gap.ChainAux.stabilizes_all",
    "Gap.ChainAux.regular_simple",
    "Gap.ChainAux.proper_le_maximal",
    "Gap.localize",
    "Gap.fixed_normal",
    "Gap.local_pair",
    "Gap.spread_card",
    "Gap.maximal_self",
    "Gap.spread_large",
    "Gap.not_separated",
    "Gap.Cross.upper",
    "Gap.Cross.no_action",
    "Gap.nilpotent",
    "Gap.Cross.sup_of_perm",
    "Gap.Cross.card_prod",
    "Gap.Cross.card_join",
    "Gap.Cross.cyclic_le",
    "Gap.Cross.absorb",
    "Gap.Cross.projects",
    "Gap.Cross.cyc_mono",
    "Gap.Cross.cyc_pos",
    "Gap.Cross.lower",
    "Gap.Cross.Copy.act",
    "Gap.Cross.triple",
    "Gap.Cross.bad_large",
    "Gap.Cross.normalizes",
    "Gap.Cross.prime_action",
    "Gap.Cross.cover",
    "Gap.Cross.coatom_p",
    "Gap.Cross.D_good",
    "Gap.Cross.D_nonneg",
    "Gap.Cross.weight_ge",
    "Gap.Degrees.failures_zero",
    "Gap.Degrees.failures_conj",
    "Gap.Degrees.bot_good",
    "Gap.Degrees.card_cyc",
    "Gap.Degrees.cyc_pos",
    "Gap.Degrees.ambient_pos",
    "Gap.Degrees.failures_pos",
    "Gap.Degrees.complement",
    "Gap.Degrees.perfect",
    "Gap.Degrees.imperfect",
    "Gap.Degrees.two_values",
    "Gap.Degrees.scale_pos",
    "Gap.Degrees.normalized_total",
    "Gap.Degrees.chain",
    "Gap.Degrees.proper_good",
    "Gap.rules_of_two",
    "Gap.normal_max",
    "Gap.odd_card",
    "Gap.OddAux.early_pow",
    "Gap.OddAux.exceptional",
    "Gap.weighted_orbit_sum",
    "Gap.orbit_zero",
    "Gap.sylow_dvd",
    "Gap.odd_case",
    "Gap.Two.third_half",
    "Gap.Two.half_ext",
    "Gap.Two.split_halves",
    "Gap.Two.involution",
    "Gap.Two.generates",
    "Gap.Two.forbid",
    "Gap.two_case",
    "Gap.Two.generator_count",
    "Gap.Two.sum_contribution",
    "Gap.Two.cyclic_gap",
    "Gap.Two.split_product",
    "Gap.Two.incomparable_halves",
    "Gap.Two.hereditary",
    "Gap.Two.good_sup",
    "Gap.Two.kernel_le",
    "Gap.Two.kernel_good",
    "Gap.Two.kernel_half",
    "Gap.Two.half_exists",
    "Gap.Two.mem_third",
    "Gap.Two.third_le",
    "Gap.Two.perm_decompose",
    "Gap.Two.dissection",
    "Gap.Two.Dgood",
    "Gap.Two.Dnonneg",
    "Gap.Two.cyc_lt",
    "Gap.Two.order_pow",
    "Gap.Two.order_sub",
    "Gap.Two.order_drop",
    "Gap.Two.order_bound",
    "Gap.Two.contribution_le",
    "Gap.Two.contribution_lt",
    "Gap.witness",
    "Gap.answer",
    "Gap.third_value"
]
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
