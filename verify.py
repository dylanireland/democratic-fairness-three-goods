#!/usr/bin/env python3
"""Checks for the paper "Two groups, three wanted goods: five sixths can always be satisfied".

usage: python3 verify.py      (Python 3.8 or later, no packages, certificate.json in the same folder; the last line has to be CONFIRMED)

 1. the example of the introduction, by trying all divisions;
 2. the 14 planes of the affine space with eight points (Theorem 1.4);
 3. the inequality of Theorem 1.2, exactly, for many numbers c, and the values in the table;
 4. the certificate for Theorem 1.3, in integers;
 5. changed certificates, which have to be rejected;
 6. random groups: a division with at most a sixth of unsatisfied agents in each group exists.
"""
import copy, itertools, json, os, random, sys
from fractions import Fraction as F

CLAIM = F(1, 6)                                    # what is proved: at most this share of each group gets nothing


# ---------------------------------------------------------------- 1. examples
def with_nothing(group, goods):
    """number of agents of the group who get none of the goods they want, if the group gets these goods"""
    return sum(1 for wish in group if not set(wish) & set(goods))


def best(first, second, goods):
    """smallest possible value of the larger one of the two shares of agents with nothing"""
    result = F(1)
    for k in range(len(goods) + 1):
        for P in itertools.combinations(goods, k):
            Q = [g for g in goods if g not in P]
            result = min(result, max(F(with_nothing(first, P), len(first)), F(with_nothing(second, Q), len(second))))
    return result


# atlas, bike, chess set, drum, easel, frisbee, guitar; the seven wishes of the example (they are the lines of a Fano plane)
WISHES = ['abc', 'ade', 'afg', 'bdf', 'beg', 'cdg', 'cef']


def examples():
    assert with_nothing(WISHES, 'abd') == 1 and with_nothing(WISHES, 'cefg') == 0
    print('example: if North gets atlas, bike, drum and South the other four, then 1 of 7 in North and 0 of 7 in South get nothing')
    assert all(sum(1 for l in WISHES if x in l and y in l) == 1 for x, y in itertools.combinations('abcdefg', 2))
    assert best(WISHES, WISHES, 'abcdefg') == F(1, 7)
    print('no division is better: in one of the two groups at least 1 of 7 gets nothing')


# ---------------------------------------------------------------- 2. at most eight goods
def planes():
    points = range(8)                                 # three binary digits; a sum of vectors is an exclusive or
    E = [frozenset(x for x in points if bin(x & a).count('1') % 2 == e) for a in range(1, 8) for e in (0, 1)]
    assert len(set(E)) == 14 and all(len(e) == 4 and frozenset(points) - e in E for e in E)
    assert all(sum(1 for e in E if set(T) <= e) == 1 for T in itertools.combinations(points, 3))
    print('14 planes with 4 points: complements are planes, and every triple of points lies in exactly one plane')


# ---------------------------------------------------------------- 3. every c
def fits(c, D, q):
    """the condition of Theorem 1.2"""
    p = 1 - q
    return 0 < D < 1 and 0 < q < F(1, 2) and (1 - D) * (p**c + q**c) + D * q**(c - 1) <= (1 + D) / 2**c


def every_c():
    assert fits(3, F(3, 5), F(1, 3)) and (1 + F(3, 5)) / 8 == F(1, 5)
    for c in range(3, 80):
        assert fits(c, F(3, 4), (1 - F(1, c)) / 2) and F(7, 4) / 2**c < F(2, 2**c + 1)
    for c, D, q in TABLE:
        assert fits(c, D, q)
        print('  c = %2d: share of satisfied agents at least %.5f; before %.5f; not more than %.5f' % (c, 1 - (1 + D) / 2**c, 1 - F(2, 2**c + 1), 1 - F(1, 2**c)))
    print('Theorem 1.2: condition true for D = 3/4, q = (1 - 1/c)/2 and c = 3, ..., 79, and for the values of the table')


TABLE = [(3, F(3, 5), F(1, 3)), (4, F(121, 200), F(39, 100)), (5, F(61, 100), F(41, 100)), (6, F(61, 100), F(43, 100)), (8, F(61, 100), F(45, 100)), (10, F(61, 100), F(46, 100))]


# ---------------------------------------------------------------- 4. the certificate
# A state is a word with a letter for every good that has a name: P or Q (the group that gets it) or - (undecided: probability 1/2). Every good without a name goes to P with
# probability light/64. All probabilities are stored as multiples of 1/64, so a product of three of them is a multiple of 1/64^3.
class Wrong(Exception):
    pass


def need(statement, text):
    if not statement:
        raise Wrong(text)


IN_P, IN_Q = {'P': 64, 'Q': 0, '-': 32}, {'P': 0, 'Q': 64, '-': 32}


def blue(state, light, trace):
    """probability that a triple with this trace (the numbers of its goods that have a name) lies in P"""
    x = light**(3 - len(trace))
    for i in trace:
        x *= IN_P[state[i]] if i < len(state) else light
    return x


def red(state, light, trace):
    """the same for Q"""
    x = (64 - light)**(3 - len(trace))
    for i in trace:
        x *= IN_Q[state[i]] if i < len(state) else 64 - light
    return x


def put(state, i, letter):
    """the state in which the good number i has been decided; it may be a good that gets its name now"""
    return state + letter if i == len(state) else state[:i] + letter + state[i + 1:]


def blue_gain(state, i, trace):
    """gain of the undecided good i in the state, if all goods without a name are undecided"""
    if i not in trace:
        return 0
    x = 32 * 32**(3 - len(trace))
    for j in trace:
        if j != i:
            x *= IN_P[state[j]] if j < len(state) else 32
    return x


def bound_gain(letters, state, y, toward, trace):
    """upper bound for the gain of y in a state between: the other goods without a name count 1 if they are decided toward this side, otherwise 1/2"""
    if y not in trace:
        return 0
    other = 64 if toward else 32
    x = 32 * other**(3 - len(trace))
    for j in trace:
        if j != y:
            x *= letters[state[j]] if j < len(state) else other
    return x


ZERO = lambda trace: 0


def conditions(state, light, name, h):
    """the conditions t <= (blue function) + (red function) that belong to a case"""
    if name == 'B':
        return [(1, lambda T: blue(state, light, T), ZERO)]
    if name == 'R':
        return [(1, ZERO, lambda T: red(state, light, T))]
    if name in ('new, B twice', 'new, R twice'):
        b2, r2 = (2, 1) if name == 'new, B twice' else (1, 2)
        return [(1, lambda T: blue(state, light, T) + b2 * bound_gain(IN_P, state, h, light > 32, T), ZERO),
                (1, ZERO, lambda T: red(state, light, T) + r2 * bound_gain(IN_Q, state, h, light < 32, T))]
    i = h if name == 'new' else int(name) - 1
    return [(1, lambda T: blue(put(state, i, 'P'), 32, T), ZERO), (1, ZERO, lambda T: red(put(state, i, 'Q'), 32, T))]


def leaf(terms, path, h, claim):
    """a leaf: the sum of the conditions, with the given multipliers, says t <= claim"""
    need(terms and all(isinstance(z[0], int) and z[0] > 0 for z in terms), 'multipliers')
    total, use = 0, []
    for z in terms:
        if z[1] == 'case':
            m, b, r = path[z[2] - 1][3][z[3] - 1]
        elif z[1] == 'mean':
            need(len(z[2]) <= h and 0 <= z[3] <= 64 and set(z[2]) <= set('PQ-'), 'state of a mean')
            m, b, r = 1, (lambda T, z=z: blue(z[2], z[3], T)), (lambda T, z=z: red(z[2], z[3], T))
        else:
            need(z[1] == 'largest', 'kind of condition')
            state, light, y, _ = path[z[2] - 1]
            v = z[3] - 1
            need(y is not None and v != y and 0 <= v < h and (v >= len(state) or state[v] == '-'), 'comparison of gains')
            m, b, r = 0, (lambda T, s=state, y=y, v=v: blue_gain(s, y, T) - blue_gain(s, v, T)), ZERO
        total += z[0] * m
        use.append((z[0], b, r))
    traces = [T for k in range(4) for T in itertools.combinations(range(h), k)]
    top = max(sum(a * b(T) for a, b, r in use) for T in traces) + max(sum(a * r(T) for a, b, r in use) for T in traces)
    need(total > 0 and top * claim.denominator <= total * 64**3 * claim.numerator, 'a leaf does not give the bound')


def walk(node, path, h, claim, count):
    """a node of the tree with h goods that have a name"""
    count['names'] = max(count['names'], h)
    count['depth'] = max(count['depth'], len(path))
    if isinstance(node, list):
        count['leaves'] += 1
        return leaf(node, path, h, claim)
    count['divisions'] += 1
    state, light = node['state'], node['light']
    need(len(state) == h and set(state) <= set('PQ-') and 0 <= light <= 64, 'state')
    if light == 32:
        wanted = {'B', 'R', 'new'} | {str(i + 1) for i in range(h) if state[i] == '-'}
    else:
        need('-' not in state, 'undecided good in a mixed state')
        wanted = {'B', 'R'} | ({'new, B twice', 'new, R twice'} if 0 < light < 64 else set())
    need(set(node['cases']) == wanted, 'the list of cases is not complete')
    for name, child in node['cases'].items():
        chosen = h if name == 'new' else int(name) - 1 if name.isdigit() else None    # a good with the largest blue gain in this state
        walk(child, path + [(state, light, chosen, conditions(state, light, name, h))], h + name.startswith('new'), claim, count)


def check(tree, claim):
    count = dict(divisions=0, leaves=0, names=0, depth=0)
    walk(tree, [], 0, claim, count)
    return count


def rejected(tree, claim):
    try:
        check(tree, claim)
    except (Wrong, IndexError, KeyError, ValueError):
        return True
    return False


# ---------------------------------------------------------------- 5. changed certificates
def nodes(node, way=()):
    yield way, node
    if isinstance(node, dict):
        for name, child in node['cases'].items():
            yield from nodes(child, way + (name,))


def at(tree, way):
    for name in way:
        tree = tree['cases'][name]
    return tree


def changed(tree):
    tried = 0
    assert rejected(tree, F(1, 7)) and rejected(tree, F(33, 200))
    tried += 2
    for way, node in list(nodes(tree)):
        if isinstance(node, dict):
            for name in node['cases']:                    # leave out a case
                t = copy.deepcopy(tree)
                del at(t, way)['cases'][name]
                assert rejected(t, CLAIM), (way, name)
                tried += 1
        else:                                             # leave out the condition with the largest multiplier of a leaf
            t = copy.deepcopy(tree)
            l = at(t, way)
            l.remove(max(l))
            assert rejected(t, CLAIM), way
            tried += 1
    print('changed certificates (smaller claim, a missing case, a missing condition): all', tried, 'rejected')


# ---------------------------------------------------------------- 6. random groups
def random_groups(seed, instances):
    rnd = random.Random(seed)
    worst = F(0)
    for _ in range(instances):
        n = rnd.choice((6, 7, 8, 9))
        goods = '123456789'[:n]
        triples = [''.join(T) for T in itertools.combinations(goods, 3)]
        groups, LINES = [], [''.join('123456789'['abcdefg'.index(x)] for x in l) for l in WISHES]
        for _ in range(2):
            size = rnd.randint(10, 40)
            groups.append([rnd.choice(triples if rnd.random() < 0.3 or n < 7 else LINES) for _ in range(size)])
        worst = max(worst, best(groups[0], groups[1], goods))
    assert worst <= CLAIM
    print(instances, 'random pairs of groups with 6 to 9 goods: the best division never leaves more than', worst, 'of a group with nothing')


def main():
    examples()
    planes()
    every_c()
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'certificate.json')) as f:
        data = json.load(f)
    assert F(data['claim']) == CLAIM
    count = check(data['tree'], CLAIM)
    print('certificate correct:', count['divisions'], 'divisions,', count['leaves'], 'leaves, at most', count['names'], 'goods with a name, at most', count['depth'], 'divisions on a path')
    changed(data['tree'])
    random_groups(1, 300)
    print('CONFIRMED')


if __name__ == '__main__':
    sys.setrecursionlimit(10000)
    main()
