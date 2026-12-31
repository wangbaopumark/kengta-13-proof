"""Untrusted generator for the equality-case table, catalogue and 28 input lists.

Run via reproduce.py. The node tuple is (visible, cleared, cost, digs, bombs,
hatred, minimum number of shields). Only an exact comparison to a strictly
cheaper covering row can prune a node. The start, local transitions, boundary,
terminal conditions and all proposed journals are verified independently by Lean.
"""
from collections import defaultdict
from pathlib import Path
import re
import sys

src = Path(__file__).resolve().parents[1]
out = Path(sys.argv[1])
for name in ('Examples.lean', 'Catalog.lean', 'order.dat', 'order-links.dat'):
    if (out / name).exists():
        raise FileExistsError('Use a new scratch directory')

m = list(map(int, re.findall('\\d+', (src / 'Floor.lean').read_text(encoding='utf8').split('#[')[1].split(']')[0])))
sights = [int(z, 16) for z in re.findall('0x\\w+', (src / 'Terrain.lean').read_text(encoding='utf8').split('#[')[1].split(']')[0])]

# Bit indices are MT0 cell numbers.
def mask(ps):
    return sum((1 << p for p in ps))

W = mask((p for p, t in enumerate(m) if t == 1))
F = mask((p for p, t in enumerate(m) if t >= 200 and p not in (7, 20)))
items = mask((p for p, t in enumerate(m) if 1 < t < 86))
C = {t: mask((p for p, v in enumerate(m) if t == v)) for t in set(m)}

def stats(x):
    a, d, j, n, b, k, blue, t, g = ((C[i] & x).bit_count() for i in [27, 28, 29, 47, 49, 31, 32, 33, 34])
    return (a + 10, d + 10, j, n, b, 200 + 25 * k + 75 * blue + 18 * t + 178 * g)


def fee(v, a, d, q, h):
    if v == 202:
        r = 54 // (a - 5) * (21 - d)
    elif v == 203:
        r = 25 // (a - 6) * (18 - d)
    elif v == 205:
        r = 64 // (a - 12) * 8 if a > 12 else 9999
    elif v == 209:
        r = 27 // (a - 5) * 2 * (83 - d)
    elif v in (210, 211):
        r = min([(99 if v == 210 else 124) // i * i for i in range(1, a - 9)] + [9999])
    elif v == 217:
        r = 27 * (20 - d)
    elif v == 221:
        return 69 // (a - 8) * (24 - d) + 20 * q + h
    elif v == 226:
        r = (1 + 69 // a) * 2 * (30 - d)
    else:
        raise ValueError(v)
    return max(0, r - 10 * q)


def bits(x):
    while x:
        t = x & -x
        yield (t.bit_length() - 1)
        x ^= t


# Decode only the row values. This script never reads the main table's links.
raw = (out / 'rows.dat').read_bytes()

def de(r):
    x = 0
    for c in reversed(r):
        x = 64 * x + c - 48
    return x


def row(i):
    r = raw[i * 38:(i + 1) * 38]
    x = de(r[:29])
    t = de(r[29:33])
    return (x, t % 1024, t >> 10 & 7, t >> 13 & 7, t >> 16 & 31, t >> 21 & 3)

book = [row(i) for i in range(len(raw) // 38)]
index = defaultdict(list)
for i, (x, *_) in enumerate(book):
    index[x & items].append(i)

# A missed cross-bucket match just gives us extra nodes to visit.
def find(t):
    x, y, cost, n, b, h, q = t
    if cost > 751:
        return 0
    for k in index[x & items]:
        r, c, w, u, g, j = book[k]
        if c < cost and w <= n and (u <= b) and (g <= h) and (j <= q) and (x & ~r == 0):
            return k
    return -1


# In exactly the order of Options.lean, including each possible shield count.
def steps(t):
    x, y, cost, n, b, h, q = t
    a, d, j, np, bp, hp = stats(x)
    if a >= 19 and x & 1 << 20 and (not y & 1 << 20):
        yield (20, 6, (x | sights[20], y | 1 << 20, cost, n, b, h, q))
    if y & 1 << 20 and (not y & 1 << 7):
        yield (7, 7, (x, y | 1 << 7, cost, n, b, h, q))
    if n < np:
        for p in bits(x & W & ~y):
            yield (p, 0, (x | sights[p], y | 1 << p, cost, n + 1, b, h, q))
    for p in bits(x & F & ~y):
        z = x | sights[p]
        w = y | 1 << p
        if b < bp:
            yield (p, 1, (z, w, cost, n, b + 1, h, q))
        for u in range(q, j + 1):
            c = fee(m[p], a, d, u, h)
            if c + cost < hp:
                yield (p, 2 + u, (z, w, cost + c, n, b, (h // 2 if m[p] == 221 else h) + 2, u))

seed = (sights[162], 0, 0, 0, 0, 0, 0)

# Each non-silent hop sets one previously clear bit. Nodes in this queue
# therefore occur in increasing order of the number of obstacles cleared.
def forward():
    live = {seed: 0}
    todo = [seed]
    arcs = []
    for i, t in enumerate(todo):
        for p, how, s in steps(t):
            if find(s) < 0:
                if s not in live:
                    live[s] = len(todo)
                    todo.append(s)
                arcs.append((i, p, how, live[s]))
    return (live, todo, arcs)

live, todo, arcs = forward()

def terminal(t):
    x, y, cost, n, b, h, q = t
    a, d, j, np, bp, hp = stats(x)
    return a >= 19 and d >= 15 and (j >= 3) and (hp >= 1071) and (n == 4) and (b == 5) and (cost <= 680) and (y >> 7 & 1)

alive = set((i for i, t in enumerate(todo) if terminal(t)))
good = []
paths = defaultdict(list)

# Propagate possible suffixes back from putative optimal endpoints.
for i, p, k, j in reversed(arcs):
    if j in alive:
        alive.add(i)
        good.append((i, p, k, j))
        paths[i].append((p, k, j))
print('candidate successful nodes / arcs:', len(alive), len(good))

def walk(i, ps=()):
    if not paths[i]:
        yield ps
    else:
        for p, k, j in paths[i]:
            yield from walk(j, ps + ((p, k, todo[j][2] - todo[i][2]),))

allp = list(walk(0))

# Align with the statement in Pattern.lean; Lean checks both directions.
assert len(allp) == 28
def order_key(ps):
    wall = next(i for i, (p, _, _) in enumerate(ps) if p in (84, 70))
    return -wall, any(p == 70 for p, _, _ in ps), ps[11][0] == 14, ps[16][0] == 137


allp.sort(key=order_key)

def canonical(line):
    return tuple(((p, min(k, 2), 378 if p == 7 else loss) for p, k, loss in line))

words = list(map(canonical, allp))

def suffix(i):
    if i not in alive:
        return ()
    return tuple(sorted(set(map(canonical, walk(i)))))


def encode(a, sz):
    assert 0 <= a < 64 ** sz
    return bytes((48 + (a >> 6 * i & 63) for i in range(sz)))


# Pack rows and references. Bucket zero always denotes the empty list.
buckets = {(): 0}
rowBytes = bytearray()
hintBytes = bytearray()
for i, (x, y, cost, n, b, h, q) in enumerate(todo):
    rest = suffix(i)
    cat = buckets.setdefault(rest, len(buckets))
    assert h < 32 and cost < 1024 and (q <= 3)
    fields = cost + (n << 10) + (b << 13) + (h << 16) + (q << 21)
    rowBytes += encode(x, 29) + encode(fields, 4) + encode(len(hintBytes), 5)
    rowBytes += encode(y, 29) + encode(cat, 4) + encode(0, 5)
    for p, how, s in steps(todo[i]):
        k = find(s)
        hintBytes += encode(k if k >= 0 else len(book) + live[s], 4)
print('nodes, buckets, requests, max hate:', len(todo), len(buckets), len(hintBytes) // 4, max((s[5] for s in todo)))
(out / 'order.dat').write_bytes(rowBytes)
(out / 'order-links.dat').write_bytes(hintBytes)

# Express all nonempty suffix sets using the reader-facing Pattern.lean.
lines = [
    'import Pattern',
    'namespace Keng.Order',
    'set_option maxRecDepth 65536',
    'set_option maxHeartbeats 0',
    '',
    '-- Candidate suffix sets. They must satisfy the local implications of Guide.',
    'def catalog : Nat → List Word',
    '  | 0 => []',
    '  | 1 => orders'
]
assert sorted(words) == list(list(buckets)[1])
for group, i in list(buckets.items())[2:]:
    if group == ((),):
        lines.append('  | %d => [[]]' % i)
        continue
    values = []
    for w in group:
        j = next((j for j, a in enumerate(words) if a[-len(w):] == w))
        values.append(f'orders[{j}].drop {22 - len(w)}')
    lines.append('  | %d => [' % i + ', '.join(values) + ']')
lines += ['  | _ => []', '', 'end Keng.Order']
(out / 'Catalog.lean').write_text('\n'.join(lines) + '\n', encoding='utf8', newline='\r\n')

# Construct one witness per journal by walking to available items, holding
# back blue 112 until after 58 and all shields until after both guards.
def directions(a):
    for d, z in enumerate([-13, 1, 13, -1]):
        b = a + z
        if 0 <= b < 169 and (abs(z) != 1 or a // 13 == b // 13):
            yield (d, b)


def witness(path):
    at = 162
    keys = []
    seen = set()
    lost = 0
    face = 0
    for p, k, c in list(path) + [(6, 8, 0)]:

        def collect(a):
            if m[a] == 29:
                return p not in [123, 85, 58, 74, 49, 84, 70, 24, 81, 79, 52, 34]
            if a == 112:
                return 58 in seen
            return 1 < m[a] < 86

        def reach():
            hit = {at: []}
            todo = [at]
            dest = None
            for i in todo:
                for d, z in directions(i):
                    if z == p and dest is None:
                        dest = (i, hit[i], d)
                    if z in hit:
                        continue
                    if z in seen or m[z] == 0 or collect(z):
                        hit[z] = hit[i] + [d]
                        if z not in seen and collect(z):
                            return (z, hit[z], None)
                        todo.append(z)
            if dest is None:
                raise ValueError((at, p, k, c, sorted(seen)))
            return dest
        while True:
            a, walk, d = reach()
            keys += walk
            at = a
            if walk:
                face = walk[-1]
            if d is not None:
                break
            seen.add(a)
        if k < 2:
            if face != d:
                keys.append(d + 4)
                face = d
            keys.append(k + 9)
        else:
            keys.append(d)
            face = d
        seen.add(p)
        lost += 378 if p == 7 else c
        assert stats(mask(seen))[-1] > lost
    assert stats(mask(seen))[-1] - lost == 13
    return keys

lines = [
    'import Pattern',
    'set_option maxHeartbeats 0',
    'set_option maxRecDepth 65536',
    'namespace Keng.Order',
    ''
]
for i, ps in enumerate(allp):
    ks = witness(ps)
    lines.append(f'def example{i:02d} : List Nat := [')
    for j in range(0, len(ks), 36):
        lines.append('  ' + ','.join(map(str, ks[j:j + 36])) + (',' if j + 36 < len(ks) else ']'))
lines.extend([
    '', 'def examples : List (List Nat) := [',
    '  ' + ','.join('example%02d' % i for i in range(14)) + ',',
    '  ' + ','.join('example%02d' % i for i in range(14, 28)) + ']',
    'end Keng.Order',
])
(out / 'Examples.lean').write_text('\n'.join(lines) + '\n', encoding='utf8', newline='\r\n')
