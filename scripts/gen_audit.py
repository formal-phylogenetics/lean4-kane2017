#!/usr/bin/env python3
"""Generate scripts/Audit.lean from its template, scripts/Audit.lean.in.

It fills in:
- one `import all` line per module: those of this repository (`Kane2017/` and the Solution in
  `palomar/`) and of the libraries it requires (Phylogenetics, PhyloSpeciesTree), whose proofs the
  audit must see too, since the module system hides them from a plain `import`;
- the paper's results: each declaration whose docstring's first code span that is a label of
  docs/Kane2017/paper_routes.tsv names it, in the order of that file; the cited results (rows of
  environment `cited`) are the external results;
- the Challenge's theorems, as the Solution restates them.

Run from the repository root: python3 scripts/gen_audit.py [--check]
"""
from pathlib import Path
import json
import re
import sys

ROOT = Path(__file__).resolve().parent.parent
TEMPLATE = (ROOT / 'scripts' / 'Audit.lean.in').read_text()
OWN = 'Kane2017'
SOLUTIONS = ['Kane2017.Solution']
REQUIRED = {'Phylogenetics': 'Phylogenetics', 'PhyloSpeciesTree': 'PhyloSpeciesTree'}


def package_dir(name):
    manifest = json.loads((ROOT / 'lake-manifest.json').read_text())
    for p in manifest['packages']:
        if p['name'] == name and p['type'] == 'path':
            return (ROOT / p['dir']).resolve()
    return ROOT / '.lake' / 'packages' / name


def modules(base, root):
    mods = [str(p.relative_to(base))[:-5].replace('/', '.') for p in sorted((base / root).rglob('*.lean'))]
    return ([root] if (base / f'{root}.lean').is_file() else []) + mods


def labelled():
    rows = [l.rstrip('\n').split('\t') for l in (ROOT / 'docs' / OWN / 'paper_routes.tsv').open()
            if l.strip() and not l.startswith('#')]
    labels = [r[0] for r in rows]
    cited = {r[0] for r in rows if r[1] == 'cited'}
    found = {}
    for f in sorted((ROOT / OWN).rglob('*.lean')):
        text = f.read_text()
        rel = f.relative_to(ROOT).parts
        ns = '.'.join(rel[1:3]) if rel[1] == 'External' else OWN
        for m in re.finditer(r'/--((?:(?!-/).)*)-/\s*(?:@\[[^\]]*\]\s*)?(?:open Classical in\s*)?'
                             r'((?:private|protected|noncomputable)\s+)*(?:theorem|lemma|def)\s+([^\s({:]+)',
                             text, re.S):
            if m.group(2):
                continue
            lab = next((x for x in re.findall(r'`([^`]+)`', m.group(1)) if x in labels), None)
            if lab:
                found.setdefault(lab, []).append(f'{ns}.{m.group(3)}')
    bad = {k: v for k, v in found.items() if len(v) > 1}
    missing = [l for l in labels if l not in found]
    if bad or missing:
        sys.exit(f'labels named twice: {bad}; labels with no declaration: {missing}')
    # the cited results are also endpoints of the routes, so that a proof's use of them shows
    paper = [(l, found[l][0]) for l in labels]
    ext = [(l, found[l][0]) for l in labels if l in cited]
    return paper, ext


def challenge_theorems():
    text = (ROOT / 'palomar' / OWN / 'Challenge.lean').read_text().split('-- END SHARED DEFINITIONS')[1]
    return re.findall(r'^theorem (\w+)', text, re.M)


def lean_list(items):
    return '[' + ',\n   '.join(items) + ']'


def main():
    mods = modules(ROOT, OWN) + SOLUTIONS
    for package, root in REQUIRED.items():
        mods += modules(package_dir(package), root)
    paper, ext = labelled()
    text = TEMPLATE.replace('-- IMPORTS --', '\n'.join(f'import all {m}' for m in mods))
    text = text.replace('-- EXTERNAL --', lean_list(f'("{a}", ``{b})' for a, b in ext))
    text = text.replace('-- RESULTS --', lean_list(f'("{a}", ``{b})' for a, b in paper))
    text = text.replace('-- SOLUTION --', lean_list(f'``{OWN}Challenge.{t}' for t in challenge_theorems()))
    path = ROOT / 'scripts' / 'Audit.lean'
    if '--check' in sys.argv[1:]:
        if not path.exists() or path.read_text() != text:
            sys.exit('scripts/Audit.lean differs from what scripts/gen_audit.py generates')
        print(len(mods), 'modules: scripts/Audit.lean is up to date')
    else:
        path.write_text(text)
        print(len(mods), 'modules,', len(paper), 'results')


if __name__ == '__main__':
    main()
