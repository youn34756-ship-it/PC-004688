"""Regression test only. Evaluate vertical rays from forward tangencies."""

from math import gcd
from functools import lru_cache
from small import Height


def compare(a, b):
    vertices = [(-b, 0), (0, b), (a, 0), (0, -b)]

    def step(x, y):
        for i, (u, v) in enumerate(vertices):
            if all(
                (u - x) * (s - y) < (v - y) * (r - x)
                for r, s in [vertices[i - 1], vertices[(i + 1) % 4]]
            ):
                return 2 * u - x, 2 * v - y
        raise ValueError("singular")

    @lru_cache(None)
    def inc(t, sign):
        x0, y0 = 2 * t + 1, sign * b
        x, y = x0, y0
        while True:
            x, y = step(*step(x, y))
            if x > 0 and abs(y) == b:
                break
        [(i, k)] = [
            (i, k)
            for i in [-1, 0, 1]
            for k in [-1, 0, 1]
            if x - x0 == 2 * (a * i + b * k) and y == (-y0 if (i + k) % 2 else y0)
        ]
        return i, k

    def arrow(m, n):
        t = a * m + b * n
        if t >= 0:
            return inc(t, 2 * ((m + n) % 2) - 1)
        return 0, 0

    # Four internal points in eighths of a square. Count intersections
    # with each of two vertical lines, then sample at the indicated height.
    points = [(1, 4), (4, 1), (4, 7), (7, 4)]
    U = Height(a, b)
    count = 0
    for m in range(-b, b + 1):
        low = -((m * a) // b) - 1
        crossing = []
        for i, d in [(m, 1), (m + 1, -1)]:
            for j in range(low - 1, low + 2 * b + 2):
                dx, dy = arrow(i, j)
                if dx == d:
                    crossing.append((j, d, dy))
        for n in range(low, low + 2 * b + 1):
            expected = tuple(
                2
                * sum(
                    d
                    for j, d, dy in crossing
                    if 8 * j + dy * (x if d == 1 else 8 - x) < 8 * n + y
                )
                for x, y in points
            )
            got = U.cell(m, n)[1]
            if got != expected:
                raise ValueError((a, b, m, n, got, expected))
            count += 1
    # Check the tip vertex directly on the fundamental component.
    m = n = 0
    seen = set()
    while (m, n) not in seen:
        seen.add((m, n))
        dx, dy = arrow(m, n)
        m += dx
        n += dy
    door = (a, (b * b + 2 * a * b - a * a) // (2 * b))
    if (m, n) != (0, 0) or door not in seen or U.cell(*door)[1][0] != 0:
        raise ValueError((a, b, door))
    return count


if __name__ == "__main__":
    pairs = [
        (a, b)
        for b in range(2, 16)
        for a in range(1, b)
        if a * b % 2 == 0 and gcd(a, b) == 1
    ] + [(8, 19), (11, 26), (4, 21), (22, 53)]
    total = sum(compare(a, b) for a, b in pairs)
    print(
        f"Reflection regression: {len(pairs)} orbits, {total} squares, {4*total} sectors"
    )
