#!/usr/bin/env python3
"""Second program for the paper "Two groups, three wanted goods: five sixths can always be satisfied". It shares no code with verify.py.

usage: python3 second_check.py      (Python 3.8 or later, no packages, certificate.json in the same folder; the last line has to be CONFIRMED)

 A. the certificate, with tables: a condition is stored as two lists of integers, one number for every set of goods with a name (a bit mask); when a good gets a name, every list
    is extended, because a triple that contains the new good was treated like a triple with a good without a name before;
 B. the statements of Lemma 2.1 and Lemma 4.2 for all states of small random examples, in integers;
 C. the choice in turn (proof of Theorem 1.1) as an algorithm, for agents who want 2, 3 or 4 goods;
 D. changed certificates, which have to be rejected.
"""
import json, os, re, sys
from fractions import Fraction
from random import Random

FULL = 64 * 64 * 64
SIZE = [bin(m).count('1') for m in range(1 << 12)]


class Bad(Exception):
    pass


# ------------------------------------------------------------------ A. certificate
def table(names, value):
    """list over the masks of at most three goods with a name"""
    return [value(m) if SIZE[m] <= 3 else 0 for m in range(1 << names)]


def chance(word, rest, side):
    """function mask -> 64^3 times the probability that a triple with this mask lies on the given side. side 0 is P. rest/64: probability of P for all goods beyond the word"""
    here = [{'P': (64, 0), 'Q': (0, 64), '-': (32, 32)}[z][side] for z in word]
    other = rest if side == 0 else 64 - rest
    def value(m):
        x, left, i = 1, 3, 0
        while m:
            if m & 1:
                x *= here[i] if i < len(here) else other
                left -= 1
            m >>= 1
            i += 1
        return x * other ** left
    return value


def extended(t):
    n = len(t)
    return t + [t[m] if SIZE[m] <= 2 else 0 for m in range(n)]


def replaced(word, i, z):
    w = list(word) + ['-'] * (i + 1 - len(word))
    w[i] = z
    return ''.join(w)


def half_gain(word, i, side):
    """gain of the undecided good i for one side, everything beyond the word undecided: half of the chance with i decided"""
    f = chance(replaced(word, i, 'PQ'[side]), 32, side)
    return lambda m: f(m) // 2 if m >> i & 1 else 0


def wide_gain(word, y, rest, side):
    """bound for the gain of the new good y: goods beyond the word count 1 on the side they are moved to, 1/2 on the other side"""
    moved = (rest > 32) == (side == 0)
    f = chance(word + 'PQ'[side], 64 * (1 - side) if moved else 32, side)
    return lambda m: f(m) // 2 if m >> y & 1 else 0


def conditions_of(node, name, names):
    """list of (multiple of t, table P, table Q); names counts the goods with a name inside the case"""
    w, rest = node['state'], node['light']
    zero = [0] * (1 << names)
    if name in ('B', 'R'):
        t = table(names, chance(w, rest, int(name == 'R')))
        return [(1, t, zero) if name == 'B' else (1, zero, t)]
    if name.startswith('new, '):
        y, twice = len(w), 'BR'.index(name[5])
        res = []
        for side in (0, 1):
            f, g, k = chance(w, rest, side), wide_gain(w, len(w), rest, side), 2 if side == twice else 1
            t = table(names, lambda m: f(m) + k * g(m))
            res.append((1, t, zero) if side == 0 else (1, zero, t))
        return res
    y = len(w) if name == 'new' else int(name) - 1
    return [(1, table(names, chance(replaced(w, y, 'P'), 32, 0)), zero), (1, zero, table(names, chance(replaced(w, y, 'Q'), 32, 1)))]


def verify(node, claim, names=0, known=(), chosen=(), stat=None):
    """known: conditions of the cases on the path; chosen: for every division on the path the state and the good with the largest gain"""
    stat = stat if stat is not None else [0, 0, 0]
    stat[2] = max(stat[2], names)
    if type(node) is list:
        stat[1] += 1
        T, A, B = 0, [0] * (1 << names), [0] * (1 << names)
        for term in node:
            k, kind = term[0], term[1]
            if type(k) is not int or k < 1:
                raise Bad('multiplier')
            if kind == 'case':
                one, a, b = known[term[2] - 1][term[3] - 1]
            elif kind == 'mean':
                w, rest = term[2], term[3]
                if len(w) > names or not 0 <= rest <= 64:
                    raise Bad('mean')
                one, a, b = 1, table(names, chance(w, rest, 0)), table(names, chance(w, rest, 1))
            elif kind == 'largest':
                w, y = chosen[term[2] - 1]
                v = term[3] - 1
                if y is None or v == y or not 0 <= v < names or (v < len(w) and w[v] != '-'):
                    raise Bad('largest gain')
                g, h = half_gain(w, y, 0), half_gain(w, v, 0)
                one, a, b = 0, table(names, lambda m: g(m) - h(m)), [0] * (1 << names)
            else:
                raise Bad('kind')
            T += k * one
            A = [p + k * q for p, q in zip(A, a)]
            B = [p + k * q for p, q in zip(B, b)]
        masks = [m for m in range(1 << names) if SIZE[m] <= 3]
        if T <= 0 or Fraction(max(A[m] for m in masks) + max(B[m] for m in masks), T * FULL) > claim:
            raise Bad('leaf')
        return stat
    stat[0] += 1
    w, rest, cases = node['state'], node['light'], node['cases']
    if len(w) != names or w.strip('PQ-') or not 0 <= rest <= 64:
        raise Bad('state')
    if rest != 32 and '-' in w:
        raise Bad('undecided good')
    names_of_cases = ['B', 'R']
    if rest == 32:
        names_of_cases += ['new'] + [str(i + 1) for i, z in enumerate(w) if z == '-']
    elif 0 < rest < 64:
        names_of_cases += ['new, B twice', 'new, R twice']
    if sorted(cases) != sorted(names_of_cases):
        raise Bad('cases')
    for name in names_of_cases:
        n = names + (name[:3] == 'new')
        old = known if n == names else tuple([(o, extended(a), extended(b)) for o, a, b in c] for c in known)
        y = names if name == 'new' else int(name) - 1 if name.isdigit() else None
        verify(cases[name], claim, n, tuple(old) + (conditions_of(node, name, n),), chosen + ((w, y),), stat)
    return stat


# ------------------------------------------------------------------ B. the lemmas on small examples
def lemmas(seed, plan):
    rnd, first, third = Random(seed), 0, 0
    for n, rounds in plan:
        triples = [(i, j, k) for k in range(n) for j in range(k) for i in range(j)]
        for _ in range(rounds):
            top = rnd.choice((1, 3, 30))
            w = [[rnd.randint(1, top) if rnd.random() < 0.9 else 0 for _ in triples] for side in (0, 1)]
            if n == 7:                                                               # near the Fano plane, where the lemmas have much to say
                lines = [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (1, 4, 6), (2, 3, 6), (2, 4, 5)]
                w = [[rnd.randint(0, 3) // 2 + 30 * (T in lines) for T in triples] for side in (0, 1)]
            total = [sum(x) or 1 for x in w]
            w = [[x * total[1 - side] for x in w[side]] for side in (0, 1)]          # now both sums are equal
            def potentials(z, rest):
                """64^3 times the potentials; z[i] is 0 for P, 1 for Q, 2 for a good that goes to P with probability rest/64"""
                f = [[64, 0, rest], [0, 64, 64 - rest]]
                return [sum(x * f[s][z[i]] * f[s][z[j]] * f[s][z[k]] for x, (i, j, k) in zip(w[s], triples)) for s in (0, 1)]
            limit = min(max(potentials([m >> i & 1 for i in range(n)], 0)) for m in range(1 << n))   # every t below limit is bad
            if limit == 0:
                continue
            for code in range(3 ** n):
                z = [code // 3 ** i % 3 for i in range(n)]
                free = [i for i in range(n) if z[i] == 2]
                B, R = potentials(z, 32)
                if B < limit and R < limit:                                          # Lemma 2.1
                    first += 1
                    up = [(potentials(z[:i] + [0] + z[i + 1:], 32)[0], i) for i in free]
                    assert free
                    for value, i in up:
                        if value == max(up)[0]:
                            assert value >= limit and potentials(z[:i] + [1] + z[i + 1:], 32)[1] >= limit
                if not free or rnd.random() < 0.7:
                    continue
                rest = rnd.choice([r for r in range(1, 64) if r != 32])
                B, R = potentials(z, rest)
                if B < limit and R < limit:                                          # Lemma 4.2 with the bounds for the gains
                    third += 1
                    f = [[64, 0, 64 if rest > 32 else 32], [0, 64, 64 if rest < 32 else 32]]
                    found = False
                    for y in free:
                        g = [sum(x * 32 * f[s][z[i]] * f[s][z[j]] * f[s][z[k]] // f[s][2] for x, (i, j, k) in zip(w[s], triples) if y in (i, j, k)) for s in (0, 1)]
                        found |= (B + 2 * g[0] >= limit and R + g[1] >= limit) or (B + g[0] >= limit and R + 2 * g[1] >= limit)
                    assert found
    print('Lemma 2.1 true in', first, 'states and Lemma 4.2 in', third, 'mixed states with both potentials below the limit')


# ------------------------------------------------------------------ C. choice in turn
def in_turn(c, n, w, start):
    """w: two lists of (set, weight). Side `start` moves first. Returns the weight inside P (first list) and inside Q (second list)"""
    alive, free, side = [[(set(s), x) for s, x in l] for l in w], set(range(n)), start
    while free:
        # side 0 protects the first list: it takes the good with the largest gain in this list and puts it into Q; side 1 puts a good into P
        gain = {i: sum(x * 2 ** (c - len(s)) for s, x in alive[side] if i in s) for i in free}
        i = max(sorted(free), key=lambda j: gain[j])
        free.discard(i)
        alive[side] = [(s, x) for s, x in alive[side] if i not in s]
        alive[1 - side] = [(s - {i}, x) for s, x in alive[1 - side]]
        side = 1 - side
    return [sum(x for s, x in l) for l in alive]


def turns(seed, rounds):
    rnd = Random(seed)
    for _ in range(rounds):
        c, n = rnd.choice((2, 3, 4)), rnd.randint(5, 14)
        w = []
        for side in (0, 1):
            l = [(tuple(rnd.sample(range(n), c)), rnd.randint(1, 20)) for _ in range(rnd.randint(4, 60))]
            total = sum(x for s, x in l)
            w.append([(s, Fraction(x, total)) for s, x in l])
        D = max(min(sum(x for s, x in l if y in s) for l in w) for y in range(n))
        assert any(max(in_turn(c, n, w, start)) <= (1 + D) / 2 ** c for start in (0, 1))
    print('choice in turn: the bound of Theorem 1.1 is true for', rounds, 'random examples')


# ------------------------------------------------------------------ D. changed certificates
def refused(tree, claim=Fraction(1, 6)):
    try:
        verify(tree, claim)
    except (Bad, IndexError):
        return True
    return False


def changes(text):
    count = 0
    lines = text.split('\n')
    def test(i, line):
        assert refused(json.loads('\n'.join(lines[:i] + [line] + lines[i + 1:]))['tree']), line
        return 1
    for i, line in enumerate(lines):
        step = re.search(r'"state":"([PQ-]*)","light":(\d+)', line)
        if step:
            word, rest = step.group(1), int(step.group(2))
            others = [(word, rest + 1 if rest < 64 else 63)] + [(word[:k] + ('Q' if z != 'Q' else 'P') + word[k + 1:], rest) for k, z in enumerate(word)]
            for w, r in others:                                                          # another probability, or one good decided in another way
                count += test(i, line.replace(step.group(0), '"state":"%s","light":%d' % (w, r)))
        if '[[' in line:                                                                 # a multiplier 0
            count += test(i, line.replace('[[', '[[0,"mean","",32],[', 1))
    assert refused(json.loads(text)['tree'], Fraction(1, 7))
    print('changed certificates (another probability or another letter at a step, a multiplier 0, the claim 1/7): all', count + 1, 'rejected')


if __name__ == '__main__':
    sys.setrecursionlimit(10000)
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'certificate.json')) as f:
        text = f.read()
    data = json.loads(text)
    a, b, c = data['claim'].split('/') + [None]
    assert (a, b) == ('1', '6')
    divisions, leaves, names = verify(data['tree'], Fraction(1, 6))
    print('certificate correct:', divisions, 'divisions,', leaves, 'leaves, at most', names, 'goods with a name; so t <= 1/6')
    lemmas(5, ((5, 40), (6, 25), (7, 5)))
    turns(7, 1500)
    changes(text)
    print('CONFIRMED')
