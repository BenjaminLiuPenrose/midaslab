"""Run under lake env after building Solution. Each local module gets a fresh process."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
from concurrent.futures import ThreadPoolExecutor

root = Path(__file__).resolve().parents[1]
os.chdir(root)
os.environ['LEAN_NUM_THREADS'] = '1'
args = argparse.ArgumentParser(description=__doc__)
args.add_argument('--jobs', type=int, choices=(1, 2, 3), default=1)
args.add_argument('--axioms-only', action='store_true')
options = args.parse_args()
config = json.loads(Path('comparator.json').read_text())
allowed = {'propext', 'Quot.sound', 'Classical.choice'}
names = config['theorem_names']
query = 'import Solution\n' + ''.join(f'#print axioms {n}\n' for n in names)
proc = subprocess.run(['lean', '--stdin'], input=query, text=True, capture_output=True)
print(proc.stdout, proc.stderr, sep='', end='', flush=True)
proc.check_returncode()
for name in names:
    match = re.search(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", proc.stdout)
    if not match or not set(match[1].split(', ')) <= allowed:
        raise SystemExit(f'Axiom audit failed for {name}')

def replay(name):
    proc = subprocess.run(['leanchecker', '-v', name], text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT)
    if proc.returncode or f'replaying {name}' not in proc.stdout.splitlines():
        raise RuntimeError(f'No successful replay of {name} ({proc.returncode})\n{proc.stdout}')
    print(proc.stdout.strip(), flush=True)

if not options.axioms_only:
    modules = ['DiamondProof.' + p.stem for p in sorted(Path('DiamondProof').glob('*.lean'))]
    with ThreadPoolExecutor(options.jobs) as pool:
        list(pool.map(replay, modules + ['Solution']))
    print('All solution modules replayed.')
