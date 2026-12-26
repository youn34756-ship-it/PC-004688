from model import *



def check(dx, dy, kind, d):
    o = Model()
    s = o.s
    n = o.N0
    b = o.b

    def sh(i, k):
        return o.shift(n, i, k)

    def refl(i, j, k):
        s.add(
            o.x[i] + o.x[j]
            == b
            - 1
            + k * (b + o.a)
            + sum(
                If(n(j, -k) - n(j, 0) == t, t * b, 0)
                for t in range(min(-k, -2 * k), max(-k, -2 * k) + 1)
            )
        )
        s.add((n(i, 0) + n(j, -k)) % 2 == 1)

    def trans(i, j, k, parity):
        s.add(
            o.x[i]
            == o.x[j]
            - k * (b + o.a)
            - sum(
                If(n(j, -k) - n(j, 0) == t, t * b, 0)
                for t in range(min(-k, -2 * k), max(-k, -2 * k) + 1)
            )
        )
        s.add((n(i, 0) - n(j, -k)) % 2 == parity)

    if kind in ["right", "left"]:
        T = o.D if kind == "right" else o.D - 2 * b
        s.add(o.T == T + d)
        refl("r", "z", d - 1)
        refl("w", "m", d - 1)
        H = -sh("z", -d) - sh("m", -d)
    elif kind == "width":
        s.add(o.K == b - d)
        trans("z", "m", d, 1)
        trans("w", "r", d, 1)
        H = -sh("m", -d) + sh("r", -d)
    else:
        s.add(o.h == 2 * b - d)
        trans("m", "r", d, 0)
        trans("z", "w", d, 0)
        H = sh("r", -d) + sh("w", -d)
    i, j = {(0, 1): (2, 1), (1, 0): (3, 0), (-1, 0): (0, 3), (0, -1): (1, 2)}[dx, dy]

    def needed(i):
        return [(), (0, 1), (2,), (0, 1, 2)][i]

    A, _ = o.cell(n, need=needed(i))
    B, (h, K, T) = o.cell(n, dx, dy, needed(j))
    s.add(
        {
            "right": T >= o.D,
            "left": T < o.D - 2 * b,
            "width": K >= b,
            "height": h >= 2 * b,
        }[kind],
        H + A[i] > 0,
        H + B[j] > 0,
    )
    res = s.check()
    print(dx, dy, kind, d, res, flush=True)
    if res != unsat:
        raise RuntimeError(res)


if __name__ == "__main__":
    for dx, dy in [(1, 0), (-1, 0), (0, 1), (0, -1)]:
        for kind, L in [
            ("right", [-1, -2, -3]),
            ("left", [0, 1, 2]),
            ("width", [1, 2]),
            ("height", [1, 2]),
        ]:
            for d in L:
                check(dx, dy, kind, d)
