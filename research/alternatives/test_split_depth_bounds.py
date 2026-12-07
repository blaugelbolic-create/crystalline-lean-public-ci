"""Finite numerical checks for split-depth bounds; not a Lean/kernel test."""

import math


def primes_below(n):
    out = []
    for q in range(2, n):
        if all(q % d for d in range(2, math.isqrt(q) + 1)):
            out.append(q)
    return out


def depth(p, m):
    j = 1
    while p**j < m:
        j += 1
    return j


def check_case(m, x1):
    ctheta = math.log(4)
    ps = primes_below(x1)
    high = [p for p in ps if p >= m]
    middle = [p for p in ps if math.sqrt(m) < p < m]
    low = [p for p in ps if p <= math.sqrt(m)]

    rmax = math.floor(math.log(math.sqrt(m), 2))
    qlow = 2 * ctheta * sum(
        math.ceil(math.log(m) / (r * math.log(2)))
        ** 2
        for r in range(1, rmax + 1)
    )
    q_actual = (
        sum(math.log(p) / p for p in high)
        + 4 * sum(math.log(p) / p for p in middle)
        + sum(depth(p, m) ** 2 * math.log(p) / p for p in low)
    )
    q_bound = (
        ctheta * (1 + math.log(x1 / m))
        + 4 * ctheta * (1 + math.log(m) / 2)
        + qlow
    )

    p2_actual = sum(
        math.log(p) / p ** (2 * depth(p, m)) for p in ps
    )
    p2_bound = ctheta * (4 / m + (23 / 7) / m**1.5)
    reciprocal_actual = sum(math.log(p) / p for p in ps)
    reciprocal_bound = ctheta * (1 + math.log(x1 / 2))

    assert q_actual <= q_bound + 1e-12
    assert p2_actual <= p2_bound + 1e-12
    assert reciprocal_actual <= reciprocal_bound + 1e-12
    return (
        len(low),
        len(middle),
        len(high),
        q_actual,
        q_bound,
        p2_actual,
        p2_bound,
        reciprocal_actual,
        reciprocal_bound,
    )


def main():
    for m, x1 in ((4, 40), (64, 500), (1024, 5000)):
        result = check_case(m, x1)
        print(
            f"m={m}, x1={x1}: bins={result[:3]}, "
            f"depth={result[3]:.9g}<={result[4]:.9g}, "
            f"p^(-2j)={result[5]:.9g}<={result[6]:.9g}, "
            f"1/p={result[7]:.9g}<={result[8]:.9g}"
        )

    assert depth(64, 64) == 1
    assert depth(8, 64) == 2  # p = sqrt(m), assigned to low range
    assert depth(7, 64) == 3
    assert depth(13, 2**20) == 6  # low-range depth is not bounded by 2
    print("depth endpoints/counterexample: (64,64)->1; (8,64)->2; "
          "(7,64)->3; (13,2^20)->6")

    y = 2 * 4 * 1 * 1 / 23
    assert math.ceil(y) == 1 and math.ceil(y) > y
    print(f"jet counterexample without scale: y={y:.9g}, ceil(y)=1>y")

    # Under x1 <= 2*m*f*a, all p<x1 have y=2*m*f*a/p>1.
    m, f, a, x1 = 64, 1, 100, 100
    for p in primes_below(x1):
        y = 2 * m * f * a / p
        assert y > 1
        assert math.ceil(y) <= 2 * y
    print("jet scale check: x1<=2*m*f*a makes ceil(y)<=2*y for p<x1")


if __name__ == "__main__":
    main()
