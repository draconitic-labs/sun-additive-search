"""Recheck the reported records using the original expression and trial division."""
from functools import lru_cache
from pathlib import Path
import re
import sys


@lru_cache(None)
def squarefree(v):
    j = 2
    while j*j <= v:
        if v % (j*j) == 0:
            return False
        j += 1
    return True


def odd_prime(p):
    if p < 3 or p % 2 == 0:
        return False
    d = 3
    while d*d <= p:
        if p % d == 0:
            return False
        d += 2
    return True


def original(n):
    terms = {}
    for k in range(n.bit_length()):
        a = 2**k
        m = 0
        while True:
            t = a + (1+n%2)*5**m
            if t+3 > n:
                break
            if (n-t) % 2 and squarefree(t):
                terms.setdefault(t, []).append((k, m))
            m += 1
    answers = []
    for i, t in enumerate(sorted(terms), start=1):
        if odd_prime(n-t):
            answers.append((i, t, n-t, terms[t]))
    return len(terms), answers


def inspect(path):
    seen = set()
    for line in path.read_text().splitlines():
        for depth, n in re.findall(r'deep (\d+) at (\d+)', line):
            depth, n = int(depth), int(n)
            if not n or n in seen:
                continue
            seen.add(n)
            total, answers = original(n)
            i, t, p, exponents = answers[0]
            assert i == depth and t+p == n
            print(n, f'{i}/{total}', t, p, exponents, len(answers), flush=True)
    print('checked', path.name, len(seen), flush=True)


if __name__ == '__main__':
    for name in sys.argv[1:]:
        inspect(Path(name))
