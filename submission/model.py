"""Local arithmetic of Sections 3–5. All solver variables are integers."""
from z3 import *
from functools import lru_cache


def sign(x):
    return If(x % 2 == 0, 1, -1)


def sel(i, ls):
    return sum(If(i == k, v, 0) for k, v in ls)


class Model:
    def __init__(self):
        self.s = SolverFor("QF_LIA")
        (
            self.m,
            self.h,
            self.K,
            self.a,
            self.b,
            self.D,
            self.q,
            self.F,
            self.E,
            self.G,
            self.P,
        ) = Ints("m h K a b D q F E G P")
        m, h, K, a, b, D, q, F, E, G, P = (
            self.m,
            self.h,
            self.K,
            self.a,
            self.b,
            self.D,
            self.q,
            self.F,
            self.E,
            self.G,
            self.P,
        )
        self.T = 2 * m - h + K + 1
        self.idx = {"m": m, "r": m - h, "z": m + K, "w": m - h + K}
        self.N = {"r": P, "m": P + F, "z": P - E, "w": P - E - F + G}
        self.x = dict(zip("rmzw", Ints("xr xm xz xw")))
        x = self.x
        self.s.add(
            0 < a,
            a < b,
            0 < D,
            D < 2 * b,
            D % 2 == 1,
            b >= 2,
            q > b,
            h >= 0,
            h < 2 * b,
            K >= 0,
            K < b,
            K <= h,
            self.T >= D - 2 * b,
            self.T < D,
        )
        self.s.add(*[And(i >= 0, i <= 1) for i in (F, E, P)], G >= -1, G <= 1)
        self.s.add(*[And(i >= 0, i < b) for i in x.values()])
        self.s.add(
            x["r"] + x["z"] - x["m"] - x["w"] == If(G == 1, b, If(G == -1, -b, 0))
        )
        self.s.add(self.n("r", 1) > P + F, self.n("z", 1) > P)
        self.calls = 0

    @lru_cache(None)
    def n(self, i, k):
        if k == 0:
            return self.N[i]
        r = Int("d" + i + str(k))
        x = self.x[i]
        a = self.a
        b = self.b
        self.s.add(
            Or(
                *[
                    And(r == k + j, x + k * a >= j * b, x + k * a < (j + 1) * b)
                    for j in range(min(0, k), max(0, k) + 1)
                ]
            )
        )
        return self.N[i] + r

    def N0(self, i, k):
        return self.n(i, k)

    def step(self, fn, i, k):
        if isinstance(k, int):
            return fn(i, k)
        k = simplify(k)
        if is_int_value(k):
            return fn(i, k.as_long())
        lo, hi = self.ranges[str(k)]
        return sel(k, [(t, fn(i, t)) for t in range(lo, hi + 1)])

    def var(self, L, H, expr=None):
        self.calls += 1
        if not hasattr(self, "ranges"):
            self.ranges = {}
        t = Int("v" + str(self.calls))
        self.ranges[str(t)] = L, H
        self.s.add(L <= t, t <= H)
        if expr is not None:
            self.s.add(t == expr)
        return t

    def shift(self, fn, i, t):
        if isinstance(t, int):
            lo = hi = t
        else:
            lo, hi = self.ranges[str(t)]
        return sum(If(t >= k, sign(fn(i, k)), 0) for k in range(1, hi + 1)) - sum(
            If(t < k, sign(fn(i, k)), 0) for k in range(lo + 1, 1)
        )

    def cell(self, fn, dx=0, dy=0, need=(0, 1, 2)):
        # m moved dx; r changes u, h changes dx-u; z changes v, w changes v-dx+u
        N = lambda i, k: self.step(fn, i, k)
        M = N("m", dx)
        base = 2 * self.P + 2 * self.F + 2 * dx - 2 * dy - M
        C = N("m", dx + 1) == M + 2

        def event(k):
            t = base + 2 - k
            if dx == dy == 0 and fn == self.N0 and k == 2:
                u = v = l = 0
            else:
                change = 2 * dx - 2 * dy + 2 - k
                if fn == self.N0:
                    lo, hi = min(0, change - dx, change - 2 * dx), max(
                        0, change - dx, change - 2 * dx
                    )
                else:
                    lo, hi = -2, 4 - k
                u = self.var(lo, hi)
                self.s.add(N("r", u) <= t, t < N("r", self.var(lo + 1, hi + 1, u + 1)))
                if fn == self.N0:
                    vl, vh = min(0, 2 * dx - hi, 2 * dx), max(0, 2 * dx - lo, 2 * dx)
                else:
                    vl, vh = -hi - 2, -lo + 2
                v = self.var(vl, vh)
                l = self.var(
                    min(0, lo) + min(0, dx * 2) - dx - (0 if fn == self.N0 else 2),
                    max(0, hi) + max(0, dx * 2) - dx + (0 if fn == self.N0 else 2),
                    v + u - dx,
                )
            R = N("r", u)
            Z = N("z", v)
            W = N("w", l)
            H = dx - u
            Zp = N("z", 1 if isinstance(v, int) else self.var(vl + 1, vh + 1, v + 1))
            self.s.add(Z <= R + 2 * H, R + 2 * H < Zp)
            if k in need:
                A = (
                    N(
                        "r",
                        -1 if isinstance(u, int) else self.var(lo - 1, hi - 1, u - 1),
                    )
                    == R - 2
                )
                B = Zp == R + 2 * H + 2
                s = W - 2 * R - 2 * H + M
                chk = [
                    And(Not(B), A, s >= 0, Not(C)),
                    And(Not(B), A, s == -1),
                    And(B, s == 0, C),
                ][k]
                diag = If(And(R == t, chk), sign(R), 0)
            else:
                diag = 0
            return u, v, l, diag

        u, v, l, top = event(2)
        bottom = -sum(event(k)[3] for k in [0, 1] if k in need)
        diff = (
            self.shift(fn, "m", dx)
            + self.shift(fn, "z", v)
            - self.shift(fn, "r", u)
            - self.shift(fn, "w", l)
        )
        return (diff, diff + 2 * bottom, diff + 2 * top, diff + 2 * (bottom + top)), (
            self.h + dx - u,
            self.K + v - dx,
            self.T + u + v,
        )
