from model import *



def dominance(sg, need=(0, 1, 2)):
    o = Model()
    s = o.s
    b = o.b
    q = o.q
    a = o.a
    D = o.D
    s.add(
        Or(o.h > 0, And(o.P == 0, o.F == 0, o.E == 0)),
        b >= 20,
        Or(q >= 3 * b, q == (b + D if sg == 1 else 3 * b - D)),
    )
    changes = [
        (-sg * b, -1, 1, 0),
        (-sg * 2 * b, -1, -1, 0),
        (-sg * (b + q), -1, -1, 1),
        (sg * q, 1, -1, b - 1),
    ]

    @lru_cache(None)
    def fn(i, k):
        j = o.idx[i] + k
        n = o.n(i, k)
        for t, d, w, x in changes:
            s.add(
                Implies(
                    j == t,
                    And(
                        sign(n) == -w,
                        o.x[i]
                        + k * a
                        + b * k
                        - sum(
                            If(n - o.N[i] == l, l * b, 0)
                            for l in range(min(k, k * 2), max(k, k * 2) + 1)
                        )
                        == x,
                    ),
                )
            )
        return n + sum(If(j == t, d, 0) for t, d, w, x in changes)

    def diff(i):
        return sum(If(o.idx[i] >= t, 2 * w, 0) for t, d, w, x in changes)

    for i in "rmzw":
        for l in range(-3, 4):
            s.add(fn(i, l + 1) > fn(i, l), fn(i, l + 1) <= fn(i, l) + 2)
    A, _ = o.cell(o.N0, need=need)
    B, _ = o.cell(fn, need=need)
    delta = diff("m") + diff("z") - diff("r") - diff("w")
    s.add(Or(*[delta + v < u for u, v in zip(A, B)]))
    res = s.check()
    print(sg, need, res, flush=True)
    if res != unsat:
        raise RuntimeError(res)


if __name__ == "__main__":
    for sg in (1, -1):
        dominance(sg)
