#!/usr/bin/env python3
# barrier_intervals.py - the numerical constants in the proof of F_*(7e-4 T) >= 4.2e-4 T, by interval arithmetic
# Paper: "Weibel Instability Threshold Proven Exact at Every Amplitude for Equal-Temperature Plasma Beams", version 3, Appendix D.7
# Author: Dave Goel. Copyright (C) Dave Goel 2026--now. Apache License, Version 2.0.
# Version 0.50, December 2026.
"""G is G[A], and F_* is the lower bound for the free energy at a given magnetic energy, both as in Section 6 of the paper, in units of T. S, D, mu and Psi are those of Appendix D.7.
psi_v(r) = exp(v r - r^2/2) = sum He_n(v) r^n/n!. Powers of r are divided out through this series, with an interval for the tail.
Every inequality is proved on subintervals; the first failure raises an error. Needs mpmath, one core, half a minute."""
from fractions import Fraction
from mpmath import iv, mp, mpf
from mpmath.libmp import to_rational

iv.dps = 30
mp.prec = iv.prec + 20                                                                # mpf() then keeps interval ends without rounding
FAST, SLOW, SHARE = iv.mpf(3), -iv.mpf(3) / 10, iv.mpf(1) / 11
EDGE, D1, TERMS = iv.mpf(31) / 100, iv.mpf(28) / 1000, 24
PI = iv.mpf(["3.14159265358979323846264338327950288419", "3.14159265358979323846264338327950288420"])
COUNT = {}


def exponential(val):
    """Encloses exp on an interval inside [-4, 4]: Taylor sum at x/256 with a proved remainder, then eight squarings. It uses only +, -, *, / and integer powers of mpmath.iv,
    which are rounded outwards. iv.exp is not used, because it rounds a value that already has a small error."""
    if not (val.a >= -4 and val.b <= 4):
        raise SystemExit("FAILED: argument of the exponential outside [-4, 4]")

    def at(end):
        part, total = end / 256, iv.mpf(1)
        for index in range(12, 0, -1):                                       # 1 + x (1 + x/2 (1 + x/3 (...)))
            total = 1 + part * total / index
        rest = 2 * abs(part) ** 13 / 6227020800                              # |x|^13/13! exp(|x|), and exp(1/64) < 2
        total = total + iv.mpf([-rest.b, rest.b])
        for _ in range(8):
            total = total * total
        return total
    return iv.mpf([at(val.a).a, at(val.b).b])


def series(speed):
    """He_n(speed)/n! for n < TERMS, and M with |sum of the later terms| <= M |r|^TERMS for |r| <= EDGE."""
    terms = [iv.mpf(1), speed]
    for n in range(2, TERMS):
        terms.append((speed * terms[n - 1] - terms[n - 2]) / n)                       # He_n = v He_(n-1) - (n-1) He_(n-2)
    # |He_n(v)|/n! <= coefficient of r^n in exp(|v| r + r^2/2) <= value of that function at r = 1; the tail is a geometric series
    majorant = exponential(abs(speed) + iv.mpf(1) / 2)                                     # sum of all majorant coefficients
    return terms, majorant / (1 - EDGE)


def first_coefficients(speed):
    """He_n(speed)/n! for n = 0..3 as exact fractions."""
    return [Fraction(1), speed, (speed ** 2 - 1) / 2, (speed ** 3 - 3 * speed) / 6]


def tail(place, power, bound):
    """Interval for (sum of the terms from TERMS on)/r^power."""
    size = iv.mpf(abs(place).b) ** (TERMS - power) * bound
    return iv.mpf([-size.b, size.b])


def polynomial(terms, place, start):
    """sum over n >= start of terms[n] r^(n - start), by Horner's rule."""
    value = iv.mpf(0)
    for term in reversed(terms[start:]):
        value = value * place + term
    return value


def enclose(number):
    """Interval that contains the exact fraction."""
    return iv.mpf(number.numerator) / number.denominator


def exact(end):
    """The end of an interval as an exact fraction."""
    return Fraction(*to_rational(mpf(end)._mpf_))


def pieces(low, high, number):
    """Intervals that cover [low, high], for exact fractions: each one contains its two exact end points, rounded outwards."""
    ends = [enclose(low + (high - low) * index / number) for index in range(number + 1)]
    cover = [iv.mpf([left.a, right.b]) for left, right in zip(ends, ends[1:])]
    joined = all(exact(left.b) >= exact(right.a) for left, right in zip(cover, cover[1:]))
    if not (exact(cover[0].a) <= low and exact(cover[-1].b) >= high and joined):
        raise RuntimeError(f"the pieces do not cover [{low}, {high}]")
    return cover


def prove(name, condition):
    COUNT[name] = COUNT.get(name, 0) + 1
    if condition is not True:
        raise RuntimeError(f"not proved: {name}, piece {COUNT[name]}")


def main():
    (fast, fast_tail), (slow, slow_tail) = series(FAST), series(SLOW)
    mixed, mixed_tail = [SHARE * one + (1 - SHARE) * two for one, two in zip(fast, slow)], SHARE * fast_tail + (1 - SHARE) * slow_tail
    # 1. scalars
    sup = PI * iv.sqrt(D1 / 3)
    prove("|f| < 0.31", (sup < EDGE) is True)
    a = iv.mpf(17) / 100
    prove("G < 0 for |a| >= 0.17", (-(a ** 2) / 2 + (iv.mpf(9) / 10 + a ** 2) * D1 / 2 < 0) is True)                    # and -a^2 (1 - D)/2 + 0.45 D decreases in |a|
    exact_fast, exact_slow = first_coefficients(Fraction(3)), first_coefficients(Fraction(-3, 10))
    prove("psi_3 = 1 + 3 r + 4 r^2 + 3 r^3 + ..., exact fractions", exact_fast == [1, 3, 4, 3])
    prove("mixture = 1 - 0.05 r^2 + 0.405 r^3 + ..., exact fractions",
          [(one + 10 * two) / 11 for one, two in zip(exact_fast, exact_slow)] == [1, 0, Fraction(-5, 100), Fraction(405, 1000)])
    largest_slope = 3 * SHARE * (1 - exponential(-4 * D1))                                                                  # |Psi'(0)| = (3/11)(1 - exp(-4 S))
    prove("|Psi'(0)| <= 0.029", (largest_slope <= iv.mpf(29) / 1000) is True)
    prove("0.89 <= exp(-4 S)", (iv.mpf(89) / 100 <= exponential(-4 * D1)) is True)
    # 2. pointwise inequalities on |r| <= 0.31
    edge = Fraction(31, 100)
    for place in pieces(-edge, edge, 400):
        four = polynomial(mixed, place, 4) + tail(place, 4, mixed_tail)                                                # (mixture - 1 + 0.05 r^2 - 0.405 r^3)/r^4
        prove("mixture <= 1 - 0.05 r^2 + 0.405 r^3 + 0.212 r^4", (four <= iv.mpf(212) / 1000) is True)
        rest = polynomial(fast, place, 4) + tail(place, 4, fast_tail)                                                  # (psi_3 - 1 - 3 r - 4 r^2 - 3 r^3)/r^4
        prove("psi_3 >= 1 + 3 r + 4 r^2 + 3 r^3", (rest >= 0) is True)
        for factor in pieces(Fraction(89, 100), Fraction(1), 8):                                                       # contains exp(-4 S) for 0 <= S <= D1, see the scalars
            two = SHARE * factor * (polynomial(fast, place, 2) + tail(place, 2, fast_tail)) + (1 - SHARE) * (polynomial(slow, place, 2) + tail(place, 2, slow_tail))
            prove("|Psi(r) - Psi(0)| <= 0.029 |r| + 0.24 r^2", (abs(two) <= iv.mpf(24) / 100) is True)
    # 3. terms with a: (exp(-af) - 1 + af) <= 0.53 a^2 f^2 and |exp(-af) - 1| (0.029 |f| + 0.24 f^2) <= 0.11 |a| f^2, then the maximum over a
    top = a * EDGE
    prove("0.53", (exponential(top) / 2 <= iv.mpf(53) / 100) is True)
    prove("0.11", (exponential(top) * (iv.mpf(29) / 1000 + iv.mpf(24) / 100 * EDGE) <= iv.mpf(11) / 100) is True)
    prove("0.007", ((iv.mpf(11) / 100) ** 2 / (4 * (iv.mpf(1) / 2 - iv.mpf(53) / 100 * D1)) <= iv.mpf(7) / 1000) is True)
    # 4. the function of S at D = D1; it is increasing in D, because 0.405 - 3 mu > 0
    prove("0.405 - 3 mu > 0", (iv.mpf(405) / 1000 - 3 * SHARE * (1 - exponential(-4 * D1)) > 0) is True)
    for s in pieces(Fraction(0), Fraction(28, 1000), 20000):
        mu = SHARE * (1 - exponential(-4 * s))
        room = D1 - s
        room = iv.mpf([max(room.a, 0), room.b])
        # -(0.05 + 4 mu) S + (0.405 - 3 mu) (3/2)^(1/2) S (D - S)^(1/2) + 0.212 (pi^2/3) D S + 8 q S^2 + 0.007 S^2, with S taken out
        inner = -(iv.mpf(5) / 100 + 4 * mu) + (iv.mpf(405) / 1000 - 3 * mu) * iv.sqrt(iv.mpf(3) / 2) * iv.sqrt(room) + iv.mpf(212) / 1000 * PI ** 2 / 3 * D1 + (8 * SHARE + iv.mpf(7) / 1000) * s
        prove("the bound of G is below 2.75e-4", (s * inner < iv.mpf(275) / 10 ** 6) is True)
    prove("F_*(7e-4 T) >= 4.2e-4 T", (iv.mpf(7) / 10 ** 4 - iv.mpf(275) / 10 ** 6 >= iv.mpf(42) / 10 ** 5) is True)
    print("proved with intervals: G[A] < 2.75e-4 T for every A with magnetic energy at most 7e-4 T")
    for name, number in COUNT.items():
        print(f"   {name}  ({number} piece{'s' if number > 1 else ''})")


if __name__ == "__main__":
    main()
