"""Arithmetic checks of the factorial version of the two solvable groups."""

from functools import cache
from itertools import product
from math import factorial, isqrt
from random import Random


def v2(n):
    return (n & -n).bit_length() - 1


@cache
def marked(m):
    n = 4
    while factorial(n) <= m:
        if factorial(n) + v2(n) == m:
            return 1
        n += 1
    return 0


@cache
def paired_marked(m):
    n = 0
    while factorial(n+4) <= m:
        s = isqrt(n)
        offset = min(n-s*s, s)
        if factorial(n+4) + offset == m:
            return 1
        n += 1
    return 0


def sign(n):
    return -1 if n % 2 else 1


def plus(v, w):
    return {i: a for i in v.keys() | w.keys() if (a := (v.get(i, 0) + w.get(i, 0)) % 3)}


def scale(v, a):
    return {i: b for i, x in v.items() if (b := a*x % 3)}


def shift(n, v):
    return {i+n: a for i, a in v.items()}


def chi(v):
    return sum(sign(i)*a for i, a in v.items()) % 3


def form(v, w, marker=marked):
    total = 0
    for i, a in v.items():
        for j, b in w.items():
            if i < j:
                total += a*b*sign(i)*marker(j-i)
            elif j < i:
                total -= a*b*sign(j)*marker(i-j)
    return total % 3


def witness(v, d, paired=False):
    lo, hi = min(v), max(v)
    h = hi-lo
    if paired:
        n = d*d+h if h < d else h*h+h+d
        step = factorial(n+4)
        marker = paired_marked
    else:
        n = max(4, d)
        while v2(n) != h or factorial(n) <= h:
            n += 1
        step = factorial(n)
        marker = marked
    assert step % d == 0
    assert [a for a in range(-h, h+1) if marker(step+a)] == [h]
    expected = sign(lo)*v[lo]*v[hi] % 3
    assert form(v, shift(step, v), marker) == expected != 0
    return step


def mul(x, y, commutator_form=form):
    v, a, n = x
    w, b, m = y
    moved = shift(n, w)
    return plus(v, moved), (a+sign(n)*b+6*commutator_form(v, moved)) % 9, n+m


def inv(x):
    v, a, n = x
    return shift(-n, scale(v, -1)), -sign(n)*a % 9, -n


one = ({}, 0, 0)


def power(x, n):
    assert n >= 0
    result = one
    while n:
        if n % 2:
            result = mul(result, x)
        x = mul(x, x)
        n //= 2
    return result


def conjugate(g, x, law=mul):
    return law(law(g, x), inv(g))


def commutator(x, y, law=mul):
    return law(conjugate(x, y, law), inv(y))


def image(x, y):
    assert x[0] == y[0] and x[2] == y[2]
    return (y[1]-x[1]) % 9, x[2] % 2


def dihedral(x, y):
    a, n = x
    b, m = y
    return (a+sign(n)*b) % 9, (n+m) % 2


def sync_pair(v, n, random):
    return (v, 3*random.randrange(3), n), (v, chi(v)+3*random.randrange(3), n)


def main():
    if not __debug__:
        raise SystemExit("Run Python with assertions enabled to check the samples.")
    vectors = [{i: a for i, a in zip(range(-2, 3), coeffs) if a}
               for coeffs in product(range(3), repeat=5)]
    witnesses = 0
    for v in vectors[1:]:
        for d in range(1, 10):
            witness(v, d)
            witness(v, d, paired=True)
            witnesses += 1
    assert form({}, shift(100, {})) == 0

    random = Random(823)
    nonzero_examples = 0
    for _ in range(600):
        v, w, u = [shift(random.randrange(-40, 41), random.choice(vectors))
                   for _ in range(3)]
        n, m, l = [random.randrange(-12, 13) for _ in range(3)]
        assert form(v, v) == 0 and (form(v, w)+form(w, v)) % 3 == 0
        assert form(v, plus(w, u)) == (form(v, w)+form(v, u)) % 3
        assert form(shift(n, v), shift(n, w)) == sign(n)*form(v, w) % 3
        assert chi(shift(n, v)) == sign(n)*chi(v) % 3
        x, y, z = [sync_pair(a, b, random) for a, b in [(v, n), (w, m), (u, l)]]
        for a, b, c in zip(x, y, z):
            assert mul(a, inv(a)) == mul(inv(a), a) == one
            assert mul(a, mul(b, c)) == mul(mul(a, b), c)
            base = (a[0], a[1], 0)
            assert power(base, 3) == ({}, 3*a[1] % 9, 0)
        xy = [mul(a, b) for a, b in zip(x, y)]
        assert xy[0][1] % 3 == 0 and xy[1][1] % 3 == chi(xy[1][0])
        assert image(*xy) == dihedral(image(*x), image(*y))
        if not chi(v):
            continue
        p = (v, x[1][1], 0)
        d = random.randint(1, 9)
        step = witness(v, d)
        # The following checks every kind of lift used in the proof:
        # only its displacement enters the vector part of the conjugate.
        g = (w, y[1][1], step)
        q = conjugate(g, p)
        c = commutator(p, q)
        assert q[0] == shift(step, v)
        assert c != one and c in [power(p, 3), power(p, 6)]
        assert c == ({}, 3*form(v, shift(step, v)), 0)
        nonzero_examples += 1

    v = {0: 1}
    p, g = (v, 1, 0), ({1: 1}, chi({1: 1}), 3)
    displacement = witness(v, 3)
    t = power(g, displacement//3)
    assert commutator(p, conjugate(t, p)) != one
    def untwisted(x, y):
        return mul(x, y, lambda _v, _w: 0)
    assert commutator(p, conjugate(t, p, untwisted), untwisted) == one

    r = image((v, 0, 0), (v, 1, 0))
    s = image(({}, 0, 1), ({}, 0, 1))
    group = {(0, 0)}
    while (larger := group | {dihedral(a, b) for a in group for b in (r, s)}) != group:
        group = larger
    assert len(group) == 18
    print(f"{witnesses} sparse-form witnesses for each of the two sequences; 600 group-law samples; "
          f"{nonzero_examples} nontrivial central commutators; image size {len(group)}")


if __name__ == "__main__":
    main()
