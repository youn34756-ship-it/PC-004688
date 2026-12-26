"""Direct integer evaluation for the small parent denominators."""

from math import gcd
from functools import lru_cache


class Height:
    def __init__(self, a, b):
        self.a, self.b = a, b
        self.N = lambda i: (a + b) * i // b

        @lru_cache(None)
        def prefix(i):
            if i == 0:
                return 0
            if i > 0:
                return prefix(i - 1) + self.sign(i)
            return prefix(i + 1) - self.sign(i + 1)

        self.S = prefix

    def sign(self, i):
        return 1 - 2 * (self.N(i) % 2)

    def last(self, t):
        return ((t + 1) * self.b - 1) // (self.b + self.a)

    def cell(self, m, n):
        N, S = self.N, self.S
        t = 2 * m - 2 * n - N(m)

        def event(k):
            r = self.last(t - k)
            h = m - r
            z = self.last(N(r) + 2 * h)
            w = z - h
            A = N(r) - N(r - 1) == 2
            B = N(z + 1) - N(r) - 2 * h == 2
            C = N(m + 1) - N(m) == 2
            s = N(w) - 2 * N(r) - 2 * h + N(m)
            select = [
                not B and A and s >= 0 and not C,
                not B and A and s == -1,
                B and s == 0 and C,
            ][k]
            return r, w, z, self.sign(r) if N(r) == t - k and select else 0

        r, w, z, up = event(2)
        L = S(m) + S(z) - S(r) - S(w)
        bot = L - 2 * (event(0)[3] + event(1)[3])
        top = L + 2 * up
        return (m - r, z - m, r + z + 1), (L, bot, top, bot + top - L)


def run():
    parents = pairs = squares = 0
    for b in range(2, 20):
        for a in range(1, b):
            if a * b % 2 or gcd(a, b) != 1:
                continue
            D = (-pow(a + b, -1, 2 * b)) % (2 * b)
            U = Height(a, b)
            parents += 1
            test = []
            for m in range(-2 * b, 2 * b + 1):
                for Z in range(-1, 2 * b):
                    n = Z - (a * m // b)
                    (h, K, T), A = U.cell(m, n)
                    if h < 2 * b and K < b and D - 2 * b <= T < D and max(A) > 0:
                        test.append((m, n, A))
            for sg in [-1, 1]:
                tail = False
                for q in range(b + 1, 8 * b + 1):
                    p, rem = divmod(a * q + sg, b)
                    if rem or p * q % 2 or not 0 < p < q:
                        continue
                    pairs += 1
                    V = Height(p, q)
                    for m, n, A in test:
                        squares += 1
                        B = V.cell(m, n)[1]
                        if any(x > 0 and x > y for x, y in zip(A, B)):
                            raise ValueError((a, b, p, q, m, n, A, B))
                    if q >= 6 * b:
                        tail = True
                        break
                if not tail:
                    raise RuntimeError((a, b, sg))
    print(
        f"Small branch: {parents} parents, {pairs} representatives, {squares} squares"
    )


if __name__ == "__main__":
    run()
