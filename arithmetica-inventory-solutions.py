#!/usr/bin/env python3
"""Check Diophantus' own numerical solutions against the systems of the Book tables.

    python3 arithmetica-inventory-solutions.py > results/arithmetica-inventory-solutions.txt
    python3 arithmetica-inventory-solutions.py --lean

Reads arithmetica-inventory-solutions.toml (one record per problem, or per case of a problem):
Diophantus' given numbers and his answer, read in Heath's translation (1910), and the system of
the problem as the Book table of arithmetica-inventory.typ states it, written out in full. Where
Diophantus states his answer in other terms than the table's unknowns (the squares rather than
their sides, say), `link` equations connect the two. For each record the checker
  - evaluates the definitions in order (such as s = x + y + z, or k, t for a right triangle);
  - solves for the remaining unknowns, the square roots and cube roots: an equation `u^2 = E` or
    `E = u^2` (or `u = E`) with u unknown and E known gives u (it must be rational);
  - checks every equation and inequality exactly, over Q;
  - prints the system of the Book table next to it, so that the two can be compared.
A solution in terms of a parameter is checked at the sample values the record lists. A record
marked `expect = "fail"` must fail (II.18, whose numbers in the text belong to II.17). The
checker also lists the table rows that have no record, and exits with status 1 if a check fails.
With --lean it writes lean/Arithmetica/Solutions.lean instead: one theorem per record (per
sample value), stating the table's system for Diophantus' numbers with the roots as rational
witnesses, proved by norm_num; and it updates the #print axioms lines of lean/Axioms.lean.
Python 3.11 or later, standard library only.
"""
import ast, re, sys, textwrap, tomllib
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent
DATA = ROOT / 'arithmetica-inventory-solutions.toml'
ARTICLE = ROOT / 'arithmetica-inventory.typ'


def parse(src):
    """An expression with + - * / ^ and parentheses, numbers and names, as a Python AST."""
    tree = ast.parse(src.replace('^', '**'), mode='eval').body
    for node in ast.walk(tree):
        ok = (ast.BinOp, ast.UnaryOp, ast.Constant, ast.Name, ast.Load, ast.Add, ast.Sub,
              ast.Mult, ast.Div, ast.Pow, ast.USub, ast.UAdd)
        if not isinstance(node, ok):
            raise ValueError('not allowed in %r: %s' % (src, type(node).__name__))
        if isinstance(node, ast.Constant) and not isinstance(node.value, int):
            raise ValueError('only integer literals: %r' % src)
    return tree


def names(tree):
    return {n.id for n in ast.walk(tree) if isinstance(n, ast.Name)}


def ev(tree, env):
    """The exact value of tree in env (a dict of Fractions)."""
    if isinstance(tree, ast.Constant): return Fraction(tree.value)
    if isinstance(tree, ast.Name): return env[tree.id]
    if isinstance(tree, ast.UnaryOp):
        v = ev(tree.operand, env)
        return -v if isinstance(tree.op, ast.USub) else v
    a, b = ev(tree.left, env), ev(tree.right, env)
    op = tree.op
    if isinstance(op, ast.Add): return a + b
    if isinstance(op, ast.Sub): return a - b
    if isinstance(op, ast.Mult): return a * b
    if isinstance(op, ast.Div): return a / b
    if isinstance(op, ast.Pow):
        if b.denominator != 1: raise ValueError('fractional exponent')
        return a ** int(b)
    raise ValueError(op)


def iroot(n, k):
    """The nonnegative integer k-th root of n >= 0 if it exists, else None."""
    if n < 0: return None
    r = round(n ** (1.0 / k)) if n < 2 ** 1000 else int(n ** (1.0 / k))
    for c in (r - 1, r, r + 1):
        if c >= 0 and c ** k == n: return c
    lo, hi = 0, 1 << (n.bit_length() // k + 1)
    while lo < hi:
        mid = (lo + hi) // 2
        if mid ** k < n: lo = mid + 1
        else: hi = mid
    return lo if lo ** k == n else None


def qroot(q, k):
    """A rational k-th root of q (the nonnegative one; for odd k also of negative q), or None."""
    if q < 0:
        if k % 2 == 0: return None
        r = qroot(-q, k)
        return None if r is None else -r
    a, b = iroot(q.numerator, k), iroot(q.denominator, k)
    return None if a is None or b is None else Fraction(a, b)


def power_of_unknown(tree, env):
    """(name, k) if tree is `name` or `name ^ k` with name not yet known."""
    if isinstance(tree, ast.Name) and tree.id not in env: return tree.id, 1
    if (isinstance(tree, ast.BinOp) and isinstance(tree.op, ast.Pow)
            and isinstance(tree.left, ast.Name) and tree.left.id not in env
            and isinstance(tree.right, ast.Constant)):
        return tree.left.id, tree.right.value
    return None


REL = re.compile(r'\s*(<=|>=|=|<|>)\s*')


def check(rec):
    """Check one record, at each value of its parameter if it has `sample`; returns (ok, lines
    of report)."""
    if 'sample' in rec:
        (t, vals), = rec['sample'].items()
        ok, out = True, []
        for v in vals:
            ok1, out1 = check_at(rec, {t: ev(parse(v), {})})
            ok = ok and ok1
            out += ['    at %s = %s:%s' % (t, v, '' if ok1 else ' FAILED')] + out1
        return ok, out
    return check_at(rec, {})


def check_at(rec, env, info=None):
    """Check rec with the parameter values env; returns (ok, lines of report). If info is a dict,
    it receives the relations, their truth values and the roots, for the Lean generator."""
    out = []
    env = dict(env)
    for key in ('given', 'solution'):
        for k, v in rec.get(key, {}).items():
            env[k] = ev(parse(str(v)), env)
    for k, v in rec.get('define', {}).items():
        env[k] = ev(parse(v), env)
    if not rec.get('numbers', True):
        return True, ['    (no numerical solution in Heath)']
    rels = []
    for s in rec.get('link', []) + rec['system']:
        parts = REL.split(s)
        if len(parts) != 3: raise ValueError('one relation per entry: %r' % s)
        rels.append((s, parse(parts[0]), parts[1], parse(parts[2])))
    # solve for the roots
    progress = True
    while progress:
        progress = False
        for s, l, op, r in rels:
            if op != '=': continue
            for a, b in ((l, r), (r, l)):
                pu = power_of_unknown(a, env)
                if pu and names(b) <= env.keys():
                    val = qroot(ev(b, env), pu[1])
                    if val is None:
                        out.append('    not a rational %s: %s = %s' %
                                   ({1: 'number', 2: 'square', 3: 'cube'}.get(pu[1], 'power'),
                                    ast.unparse(b), ev(b, env)))
                        return False, out
                    env[pu[0]] = val; progress = True
                    break
    ok = True
    truth = []
    for s, l, op, r in rels:
        missing = (names(l) | names(r)) - env.keys()
        if missing:
            out.append('    unknown %s in %s' % (', '.join(sorted(missing)), s)); ok = False
            truth.append(None)
            continue
        a, b = ev(l, env), ev(r, env)
        good = {'=': a == b, '<': a < b, '>': a > b, '<=': a <= b, '>=': a >= b}[op]
        truth.append(good)
        if not good:
            out.append('    FAILS: %s   (%s %s %s)' % (s, a, op, b)); ok = False
    roots = {k: v for k, v in env.items()
             if k not in rec.get('given', {}) and k not in rec.get('solution', {})
             and k not in rec.get('define', {}) and k not in rec.get('sample', {})}
    if info is not None:
        info.update(rels=rels, truth=truth, roots=roots)
    if roots:
        out.append('    roots: ' + ', '.join('%s = %s' % kv for kv in roots.items()))
    return ok, out


def table_rows():
    """The Book tables of the article: id -> system column (the problem column where the system
    column is empty because the problem already states the system)."""
    s = ARTICLE.read_text()
    body = s[s.index('= Book I <sec-b1>'):s.index('= What is not done')]
    rows = {}
    for line in body.splitlines():
        if not line.startswith('  ['): continue
        cells, depth, cur = [], 0, ''
        for ch in line:
            if ch == '[':
                if depth: cur += ch
                else: cur = ''
                depth += 1
            elif ch == ']':
                depth -= 1
                if depth: cur += ch
                else: cells.append(cur)
            elif depth: cur += ch
        if len(cells) >= 3: rows[cells[0]] = cells[2] or cells[1]
    return rows


# ---------------------------------------------------------------- the Lean file

LEAN = ROOT / 'lean' / 'Arithmetica' / 'Solutions.lean'
AXIOMS = ROOT / 'lean' / 'Axioms.lean'
WIDTH = 100
PREC = {ast.Add: 65, ast.Sub: 65, ast.Mult: 70, ast.Div: 70, ast.Pow: 75}
LOP = {ast.Add: '+', ast.Sub: '-', ast.Mult: '*', ast.Div: '/', ast.Pow: '^'}
LREL = {'=': '=', '<': '<', '>': '>', '<=': '≤', '>=': '≥'}
LNEG = {'=': '≠', '<': '≥', '>': '≤', '<=': '>', '>=': '<'}


def lean(tree, ctx=0):
    """tree as a Lean term, parenthesized for a context of binding power ctx."""
    if isinstance(tree, ast.Constant): return str(tree.value)
    if isinstance(tree, ast.Name): return tree.id
    if isinstance(tree, ast.UnaryOp):
        arg = lean(tree.operand, 1000)
        t = '-' + arg if isinstance(tree.op, ast.USub) else arg
        return '(%s)' % t if ctx > 65 and isinstance(tree.op, ast.USub) else t
    p = PREC[type(tree.op)]
    if isinstance(tree.op, ast.Pow): l, r = lean(tree.left, p + 1), lean(tree.right, p)
    else: l, r = lean(tree.left, p), lean(tree.right, p + 1)
    t = '%s %s %s' % (l, LOP[type(tree.op)], r)
    return '(%s)' % t if p < ctx else t


def lean_q(q):
    """A Fraction as a Lean numeral."""
    return str(q.numerator) if q.denominator == 1 else '%d / %d' % (q.numerator, q.denominator)


def fill(first, pieces, sep, indent, last=''):
    """Lines of at most WIDTH characters: first, then pieces joined by sep (which ends a line
    when the next piece does not fit), the continuation lines indented, and last at the end."""
    lines, cur = [], first
    for i, p in enumerate(pieces):
        tail = last if i == len(pieces) - 1 else sep.rstrip()
        if i == 0: cand = cur + p
        else: cand = cur + sep + p
        if len(cand + tail) <= WIDTH or cur.strip() == '':
            cur = cand
        else:
            lines.append(cur + sep.rstrip())
            cur = ' ' * indent + p
    lines.append(cur + last)
    return lines


def lean_name(pid):
    return re.sub(r'[^A-Za-z0-9]+', '_', pid).strip('_')


def lean_theorem(rec, name, env0, where):
    """The Lean theorem for rec at the parameter values env0 (a dict), as a list of lines."""
    info = {}
    ok, out = check_at(rec, env0, info)
    expect_fail = rec.get('expect') == 'fail'
    if ok == expect_fail: raise ValueError('%s: the check does not come out as expected' % name)
    defs = []
    for key in ('sample', 'given', 'solution', 'define'):
        for k, v in rec.get(key, {}).items():
            if key == 'sample': v = where
            defs.append((k, lean(parse(str(v)))))
    # only the derived quantities the relations use; every given number and every value of the
    # answer must be used
    need = set().union(*(names(l) | names(r) for _, l, _, r in info['rels']))
    for k, v in reversed(defs):
        if k in need: need |= names(parse(v.replace('^', '**')))
    for key in ('given', 'solution'):
        for k in rec.get(key, {}):
            if k not in need: raise ValueError('%s: %s is not used' % (name, k))
    defs = [(k, v) for k, v in defs if k in need]
    conj = []
    for (s, l, op, r), good in zip(info['rels'], info['truth']):
        rel = LREL[op] if good else LNEG[op]
        conj.append('%s %s %s' % (lean(l), rel, lean(r)))
    roots = list(info['roots'].items())
    # the docstring
    case = '; %s' % rec['case'] if 'case' in rec else ''
    head = "**%s** (Heath, p. %s%s)" % (rec['id'], rec.get('heath', '?'), case)
    if expect_fail:
        body = ("The numbers in the text do not solve the system of the Book table: of its "
                "relations, those negated here fail.")
    elif 'sample' in rec:
        body = ("Diophantus' answer, in terms of a parameter, satisfies the system of the Book "
                "table at %s = %s." % (next(iter(rec['sample'])), where))
    else:
        body = "The given numbers and Diophantus' answer satisfy the system of the Book table."
    if roots: body += ' The roots are rational.'
    if 'note' in rec: body += ' ' + ' '.join(rec['note'].split())
    lines = textwrap.wrap(head + '. ' + body.replace('-/', '- /') + ' -/', WIDTH,
                          initial_indent='/-- ')
    # the statement
    binders = ['(%s : ℚ)' % ' '.join(k for k, _ in defs)]
    binders += ['(e_%s : %s = %s)' % (k, k, v) for k, v in defs]
    lines += fill('theorem %s ' % name, binders, ' ', 4, ' :')
    ex = '∃ %s : ℚ, ' % ' '.join(k for k, _ in roots) if roots else ''
    lines += fill('    ' + ex, conj, ' ∧ ', 6, ' := by')
    # the proof
    hyps = ['e_' + k for k, _ in reversed(defs)]
    lines += fill('  subst ', hyps, ' ', 2, '')[:1]
    rest = fill('  subst ', hyps, ' ', 2, '')[1:]
    lines += ['  subst ' + l.strip() for l in rest]
    if roots:
        lines += fill('  refine ⟨', [lean_q(v) for _, v in roots] + ['?_'], ', ', 4, '⟩')
    lines.append('  norm_num')
    return lines


def write_lean(recs):
    """Write lean/Arithmetica/Solutions.lean and its #print axioms lines in lean/Axioms.lean."""
    out, thms, skipped, used = [], [], [], {}
    for rec in recs:
        if not rec.get('numbers', True):
            skipped.append(rec['id']); continue
        base = lean_name(rec['id'])
        used[base] = used.get(base, 0) + 1
        if used[base] > 1: base += '_%d' % used[base]
        if 'sample' in rec:
            (t, vals), = rec['sample'].items()
            for i, v in enumerate(vals, 1):
                name = '%s_at%d' % (base, i)
                out += [''] + lean_theorem(rec, name, {t: ev(parse(v), {})}, v)
                thms.append(name)
        else:
            out += [''] + lean_theorem(rec, base, {}, None)
            thms.append(base)
    doc = textwrap.wrap(
        "Plan item 9, the transcription check: Diophantus' own numerical solutions, read in "
        "Heath's translation (1910), satisfy the systems of the Book tables of "
        "`arithmetica-inventory.typ`. Generated by `arithmetica-inventory-solutions.py --lean` "
        "from `arithmetica-inventory-solutions.toml`; do not edit. Each theorem takes the given "
        "numbers, Diophantus' answer and the derived quantities (such as `s = x + y + z`, or `k`, "
        "`t` of a right triangle) as hypotheses, and states the table's system, with the square "
        "and cube roots as rational witnesses; `norm_num` checks it over ℚ. Where the answer "
        "depends on a parameter, the theorem is stated at the sample values of the data file "
        "(`_at1`, ...). In II.18 the numbers of the text belong to II.17: its theorem states which "
        "relations fail. Without numbers in Heath, and so without a theorem: %s."
        % ', '.join(skipped), WIDTH)
    text = ['import Mathlib.Tactic.NormNum', '', '/-!', '# Diophantus\' solutions', ''] + doc
    text += ['-/', '', 'namespace Arithmetica.Solutions'] + out
    text += ['', 'end Arithmetica.Solutions', '']
    LEAN.write_text('\n'.join(text))
    ax = [l for l in AXIOMS.read_text().split('\n')
          if not l.startswith('#print axioms Arithmetica.Solutions.')]
    while ax and ax[-1] == '': ax.pop()
    ax += ['#print axioms Arithmetica.Solutions.' + t for t in thms]
    AXIOMS.write_text('\n'.join(ax) + '\n')
    print('wrote %s: %d theorems (%d records without numbers)' % (LEAN, len(thms), len(skipped)))


def main():
    data = tomllib.loads(DATA.read_text())
    recs = data['problem']
    if sys.argv[1:] == ['--lean']:
        write_lean(recs); return
    rows = table_rows()
    nfail = 0
    seen = set()
    for rec in recs:
        pid = rec['id']; seen.add(pid)
        case = (' (%s)' % rec['case']) if 'case' in rec else ''
        ok, out = check(rec)
        expect_fail = rec.get('expect') == 'fail'
        status = ('ok' if ok else 'FAILED') if not expect_fail else \
            ('fails, as expected' if not ok else 'UNEXPECTEDLY OK')
        if ok == expect_fail: nfail += 1
        print('%s%s  [Heath p. %s]  %s' % (pid, case, rec.get('heath', '?'), status))
        print('    table:    %s' % rows.get(pid, '(no row)'))
        print('    system:   %s' % '; '.join(rec['system']))
        if 'link' in rec: print('    link:     %s' % '; '.join(rec['link']))
        g = ', '.join('%s = %s' % kv for kv in rec.get('given', {}).items())
        if g: print('    given:    ' + g)
        sol = ', '.join('%s = %s' % kv for kv in rec.get('solution', {}).items())
        print('    solution: ' + sol)
        for line in out: print(line)
        if 'note' in rec:
            print(textwrap.fill(' '.join(rec['note'].split()), 100,
                                initial_indent='    note:     ', subsequent_indent=' ' * 14))
    missing = [r for r in rows if r not in seen]
    print()
    print('%d records for %d of the %d table rows; %d failed.' %
          (len(recs), len(seen & rows.keys()), len(rows), nfail))
    if missing: print('Rows without a record: ' + ', '.join(missing))
    extra = sorted(seen - rows.keys())
    if extra: print('Records without a row: ' + ', '.join(extra))
    sys.exit(1 if nfail else 0)


if __name__ == '__main__':
    main()
