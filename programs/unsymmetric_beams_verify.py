#!/usr/bin/env python3
# unsymmetric_beams_verify.py - proof by interval arithmetic of the inequality in Step 4 of the proof of Theorem 14(b) (relativistic beams with any zero-mean drifts, |u| <= 9/10)
# Paper: "Weibel Instability Threshold Proven Exact at Every Amplitude for Equal-Temperature Plasma Beams", version 3, Appendix C
# Author: Dave Goel. Copyright (C) Dave Goel 2026--now. Apache License, Version 2.0.
# Version 2.10, December 2026. Every operation is rounded outward; no library function except the square root is used in the proof.
"""Run:  python3 unsymmetric_beams_verify.py all      the proof, one core, a few seconds; needs numpy
      python3 unsymmetric_beams_verify.py I        one region alone (I, II or III)

WHY EVERY STEP ENCLOSES THE EXACT VALUE
 1. The class Iv holds arrays of intervals [lo, hi]. It knows +, -, *, / and the square root. IEEE 754 demands that these five are correctly rounded, so the exact result lies
    between the two neighbours of the computed one. After each operation the lower end is moved to the next number below and the upper end to the next number above.
 2. Decimal constants are quotients of integers, computed in the class. The ends of all boxes are floating-point numbers, and neighbouring boxes share them, so the boxes cover the regions.
 3. Logarithms and powers come from four functions with proved remainders, evaluated in the class (log_ratio, heat_upper, tail_lower, power_lower); see their descriptions.
 4. An invalid operation (NaN, an infinite end, lo > hi, a divisor that is not positive) stops the program. The limits b, z -> infinity and b, z, u -> 0 are ends of finite boxes: s = 0, eta = 0,
    iota = 0, s = 1, om = 0 and u = 0. The bounds used are finite on the boxes that touch these ends and hold at every inner point of such a box. A limit at a corner may depend on the direction; no such limit is used.

THE INEQUALITY.  0 <= s <= 1, s = 10/(10+b);  om >= 0;  0 < u <= 9/10;  t = sqrt(1 + u^2 om (om+2)) - 1, theta = 1 + t.  Notation of the appendix:
 x = s om,  w = s (om+2),  rate = 1/10 + w/50,  rh = (1 + x rate)^(-1/2),  R = (t+2)/(om+2),  e = rate R,  kap = (1+t)/(2+t),  gamma = (1-u^2)^(-1/2),
 S = 10 (1-s)/gamma = s zeta;  y = K0/K1 lies between S/sqrt(S^2 + s S + s^2/10) and sqrt(S/(S+s));  N = 2 s + S y;
 chi/s = 1/(gamma^2 N),  mu = m/s = (chi/s)/(1+chi),  Pi = K1 K3/K2^2 = (S/N)^2 + 4 s/N,  p = (1+chi)/Pi,  sLam(v) = s gamma_v^4 (4 + 4 v^2) + 10 (1-s) gamma_v^3.
 H = 2 xi(t) - (1-chi)^2 c(tau (1-chi))/theta,  xi(t) = ((1+t) ln(1+t) - t)/t^2,  c(q) = (-ln(1-q) - q)/q^2,  tau = t/theta.   Also H <= xi(t) + chi.
 Divided by t^2, the inequality of the appendix is, with q2 = w rate (R/u)^2,
 (up)    11/20 - H + 3/5 q2 - (1/2) kap w R sLam(max(u, u+)) [(u rh mu - e rh^2/((1+rh) u))^+]^2 > 0,    u+ = rh u (1 + s t mu),  and u+ < 1 if the bracket is positive;
 (down)  11/20 - H + (3/5 - k) q2 > 0,    k = (1/2) kap sLam(u) e [(rh^2/(1+rh) - u^2 rh mu phi/e)^+]^2,    phi = ((1+X)^p - 1)/X,  X = s t mu.
 Facts used to cut intervals (proved in the appendix): u <= R <= 1, p <= 1, 1 <= Pi <= 2.
REGIONS.  I: om <= 2, variables (s, om, u).   II: om >= 2 and x <= 32, variables (eta, x, u), eta = 1/om, s = eta x <= 1.   III: x >= 32, variables (iota, s, u), iota = 1/x, eta = s iota."""
import sys
import time
import numpy as np

U_TOP = 0.9                       # this floating-point number is 0.9000000000000000222..., so it is larger than 9/10
HALVINGS, TERMS = 5, 9            # for the logarithm
CAP = 1000.0                      # arguments of the logarithm are at most this


def below(value):
    return np.nextafter(value, -np.inf)


def above(value):
    return np.nextafter(value, np.inf)


class Iv:
    """Arrays of intervals with outward rounding after every operation."""
    __slots__ = ("lo", "hi")

    def __init__(self, low, high=None):
        self.lo = np.asarray(low, dtype=float)
        self.hi = self.lo if high is None else np.asarray(high, dtype=float)
        if not (np.all(self.lo <= self.hi) and np.all(np.isfinite(self.lo)) and np.all(np.isfinite(self.hi))):      # also catches NaN
            raise FloatingPointError("invalid interval")

    def __add__(self, other):
        other = wrap(other)
        return Iv(below(self.lo + other.lo), above(self.hi + other.hi))

    def __sub__(self, other):
        other = wrap(other)
        return Iv(below(self.lo - other.hi), above(self.hi - other.lo))

    def __mul__(self, other):
        other = wrap(other)
        products = (self.lo * other.lo, self.lo * other.hi, self.hi * other.lo, self.hi * other.hi)
        return Iv(below(np.minimum(np.minimum(products[0], products[1]), np.minimum(products[2], products[3]))),
                  above(np.maximum(np.maximum(products[0], products[1]), np.maximum(products[2], products[3]))))

    def __truediv__(self, other):
        other = wrap(other)
        if not np.all(other.lo > 0):
            raise FloatingPointError("divisor not positive")
        return Iv(below(np.minimum(self.lo / other.lo, self.lo / other.hi)), above(np.maximum(self.hi / other.lo, self.hi / other.hi)))

    __radd__, __rmul__ = __add__, __mul__

    def __rsub__(self, other):
        return wrap(other) - self

    def __rtruediv__(self, other):
        return wrap(other) / self

    def cut(self, low, high):
        """Intersection with [low, high], for a quantity that is known to lie there."""
        return Iv(np.clip(self.lo, low, high), np.clip(self.hi, low, high))

    def sq(self):
        """The square of a quantity >= 0."""
        part = self.cut(0.0, np.inf)
        return (part * part).cut(0.0, np.inf)

    def sqrt(self):
        """The square root of a quantity >= 0."""
        part = self.cut(0.0, np.inf)
        return Iv(below(np.sqrt(part.lo)), above(np.sqrt(part.hi))).cut(0.0, np.inf)

    def low(self):
        return Iv(self.lo)

    def high(self):
        return Iv(self.hi)


def wrap(value):
    return value if isinstance(value, Iv) else Iv(value)


def ratio(top, bottom):
    return Iv(float(top)) / float(bottom)


# ---------------------------------------------------------------- logarithms and powers
def log_ratio(yy):
    """Encloses ln(1+y)/y for 0 <= y <= CAP (value 1 at y = 0).
    ln(1+y) = 2 ln(1+y'), y' = y/(1 + sqrt(1+y)), used HALVINGS times. Then ln(1+y)/y = 2/(2+y) sum_k q^k/(2k+1), q = (y/(2+y))^2; the terms from k = TERMS on lie between 0 and
    q^TERMS/((2 TERMS + 1)(1-q))."""
    factor = Iv(1.0)
    for _ in range(HALVINGS):
        step = 1 + (1 + yy).sqrt()
        factor, yy = factor * (2 / step), (yy / step).cut(0.0, np.inf)
    qq = (yy / (2 + yy)).sq()
    total, power = Iv(0.0), Iv(1.0)
    for index in range(TERMS):
        total, power = total + power / (2 * index + 1.0), power * qq
    rest = power / ((2 * TERMS + 1.0) * (1 - qq))
    return factor * (2 / (2 + yy)) * (total + Iv(np.zeros_like(rest.hi), rest.hi))


def heat_upper(tt):
    """Upper bound of xi(t) = ((1+t) ln(1+t) - t)/t^2 at t >= 0 (array). xi = int_0^1 ln(1+tr)/t dr decreases, so t may be replaced by min(t, CAP).
    For t <= 1/4: xi = 1/2 - t/6 + t^2/12 - ... = sum_k (-t)^k/((k+1)(k+2)), alternating with decreasing terms, so a sum that ends with a positive term is an upper bound."""
    point = Iv(np.minimum(tt, CAP))
    small = point.lo <= 0.25
    arg = Iv(np.where(small, point.lo, 0.0))
    series = Iv(0.0)
    for index in range(8, -1, -1):                                  # Horner form, last term +t^8/90
        series = 1 / Iv((index + 1.0) * (index + 2.0)) - arg * series
    arg = Iv(np.where(small, 1.0, point.lo))
    direct = ((1 + arg) * log_ratio(arg) - 1) / arg
    return np.where(small, series.hi, direct.hi)


def tail_lower(qq):
    """Lower bound of c(q) = (-ln(1-q) - q)/q^2 = sum_k q^k/(k+2) at 0 <= q < 1 (array). It increases, so q may be replaced by min(q, 1 - 2^-9).
    For q <= 1/2 a partial sum, because all terms are positive; otherwise -ln(1-q) = ln(1+y) with y = q/(1-q) <= 511."""
    point = np.minimum(qq, 1 - 2.0**-9)
    small = point <= 0.5
    arg, series = Iv(np.where(small, point, 0.0)), Iv(0.0)
    for index in range(24, -1, -1):
        series = 1 / Iv(index + 2.0) + arg * series
    arg = Iv(np.where(small, 0.75, point))
    odds = arg / (1 - arg)
    direct = (odds * log_ratio(odds) - arg) / (arg * arg)
    return np.where(small, series.lo, direct.lo)


def power_lower(power, xx):
    """Lower bound of ((1+X)^p - 1)/X for 0 <= p <= 1, X >= 0 (arrays). With a = p ln(1+X) it equals p ln(1+X)/X (1 + a/2 + a^2/6 + ...), and a partial sum is a lower bound,
    because all terms are positive. For X > CAP the bound 0 is used."""
    inside = xx <= CAP
    arg, power = Iv(np.where(inside, xx, 0.0)), Iv(power)
    logs = power * log_ratio(arg)
    exponent, series = logs * arg, Iv(0.0)
    for index in range(16, 0, -1):                                  # 1 + a/2 (1 + a/3 (1 + ...))
        series = 1 + exponent / (index + 1.0) * series
    return np.where(inside, np.maximum((logs * series).lo, 0.0), 0.0)


# ---------------------------------------------------------------- the inequality
def bessel_part(ss, gam):
    """chi, mu = m/s and p. S increases y, s decreases it."""
    big = (10 * (1 - ss) / gam).cut(0.0, np.inf)
    s_top, s_low, b_top, b_low = ss.high(), ss.low(), big.high(), big.low()
    y_low = (b_low / (b_low.sq() + s_top * b_low + s_top.sq() / 10).sqrt()).lo
    y_top = (b_top / (b_top + s_low)).sqrt().hi
    norm = 2 * ss + big * Iv(np.clip(y_low, 0.0, 1.0), np.clip(y_top, 0.0, 1.0))
    chi_s = 1 / (gam.sq() * norm)
    chi = ss * chi_s
    bessel = ((big / norm).sq() + 4 * ss / norm).cut(1.0, 2.0)
    return chi, chi_s / (1 + chi), ((1 + chi) / bessel).cut(0.0, 1.0)


def s_lambda(ss, speed):
    square = speed.sq()
    gam2 = 1 / (1 - square)
    return ss * gam2.sq() * (4 + 4 * square) + 10 * (1 - ss) * gam2 * gam2.sqrt()


def shape(region, box):
    """s and R; numbers: lower bounds of t, tau and 1/theta, an upper bound of kap; and the products that the region needs, each in a form that is regular on the closed region."""
    uu, usq = box[2], box[2].sq()
    if region == "I":
        ss, om = box[0], box[1]
        zz = usq * om * (om + 2)
        tt = (zz / (1 + (1 + zz).sqrt())).cut(0.0, np.inf)
        xx, ww = ss * om, ss * (om + 2)
        rr, s_t = (tt + 2) / (om + 2), ss * tt
        t_low, tau_low, inverse = tt.lo, (tt.low() / (1 + tt.low())).lo, (1 / (1 + tt.high())).lo
        kap = ((1 + tt.high()) / (2 + tt.high())).hi
    else:
        eta = box[0] if region == "II" else (box[0] * box[1]).cut(0.0, 1.0)
        ss = (box[0] * box[1]).cut(0.0, 1.0) if region == "II" else box[1]
        # rho = t/om = sqrt(eta^2 + u^2 (1 + 2 eta)) - eta increases with u and decreases with eta, because (eta + u^2)^2 <= eta^2 + u^2 (1 + 2 eta)
        rho_at = lambda ee, vv: (ee.sq() + vv.sq() * (1 + 2 * ee)).sqrt() - ee
        rho = Iv(np.maximum(rho_at(eta.high(), uu.low()).lo, 0.0), np.maximum(rho_at(eta.low(), uu.high()).hi, 0.0))
        rr = (rho + 2 * eta) / (1 + 2 * eta)
        t_low, tau_low = (rho.low() / eta.high()).lo, (rho.low() / (eta.high() + rho.low())).lo
        inverse = (eta.low() / (eta.low() + rho.high())).lo
        kap = ((eta.low() + rho.high()) / (2 * eta.low() + rho.high())).hi
        if region == "II":
            xx, ww, s_t = box[1], box[1] * (1 + 2 * eta), box[1] * rho
        else:
            xx, ww, s_t = None, None, None
    rr = Iv(np.maximum(rr.lo, uu.lo), np.minimum(rr.hi, 1.0))
    if region != "III":
        rate = ratio(1, 10) + ww / 50
        rh2 = (1 / (1 + xx * rate)).cut(0.0, 1.0)
        w_low = np.maximum(ww.lo, 0.0)
        return ss, rr, t_low, tau_low, inverse, kap, dict(rh=rh2.sqrt(), rh2=rh2, w=ww, w_low=Iv(w_low), rate=rate, s_t=s_t)
    # region III: x rh = 1/sqrt(iota^2 + iota/10 + (1+2 eta)/50) is regular at iota = 0;  rh = iota (x rh);  w rh^2 = iota (1+2 eta) (x rh)^2;  s t rh = (x rh) rho
    iota = box[0]
    x_rh = 1 / (iota.sq() + iota / 10 + (1 + 2 * eta) / 50).sqrt()
    return ss, rr, t_low, tau_low, inverse, kap, dict(rh=(iota * x_rh).cut(0.0, 1.0), w_rh2=iota * (1 + 2 * eta) * x_rh.sq(), st_rh=x_rh * rho, iota=iota, w_low=1 / iota.high())


def heat_bound(t_low, tau_low, inverse, chi):
    """Upper bound of H: the smaller one of the two forms."""
    xi_top = Iv(heat_upper(np.maximum(t_low, 0.0)))
    cold = (1 - chi).cut(0.0, 1.0).low()
    tail = Iv(np.maximum(tail_lower(np.maximum((Iv(np.maximum(tau_low, 0.0)) * cold).lo, 0.0)), 0.0))
    return Iv(np.minimum((2 * xi_top - cold.sq() * tail * Iv(np.maximum(inverse, 0.0))).hi, (xi_top + chi.high()).hi))


def margins(region, box):
    """Lower bounds of the left sides of (up) and (down); -inf where a bound is not available."""
    uu, usq = box[2], box[2].sq()
    ss, rr, t_low, tau_low, inverse, kap, more = shape(region, box)
    gam = 1 / (1 - usq).sqrt()
    chi, mu, power = bessel_part(ss, gam)
    first = ratio(11, 20) - heat_bound(t_low, tau_low, inverse, chi)
    u_top, u_low, half_kap = uu.high(), uu.low(), Iv(kap) / 2
    over = Iv(np.maximum((rr.low() / u_top).lo, 1.0))                                                       # R/u >= 1
    q2_low = more["w_low"] * (ratio(1, 10) + more["w_low"] / 50) * over.sq()
    rh = more["rh"]
    if region == "III":                                          # the bracket is at most u rh mu;  e rh^2 <= rate rh^2 <= 1/x, so k <= (1/2) kap sLam(u) iota rh^2
        drop = half_kap * more["w_rh2"] * rr * (uu * mu).sq()
        u_plus = uu * (rh + more["st_rh"] * mu)
        kk = half_kap * s_lambda(ss, uu) * more["iota"] * rh.sq()
    else:
        ee, part = more["rate"] * rr, more["rh2"] / (1 + rh)
        grow = more["s_t"] * mu
        bracket = (u_top * rh.high() * mu.high() - ee.low() * part.low() / u_top).cut(0.0, np.inf)           # an upper bound is needed
        drop = half_kap * more["w"] * rr * bracket.sq()
        u_plus = uu * rh * (1 + grow)
        phi = Iv(power_lower(power.lo, np.maximum(grow.hi, 0.0)))
        gain = Iv(np.maximum((u_low.sq() * rh.low() * mu.low().cut(0.0, np.inf) * phi / ee.high()).lo, 0.0))
        kk = half_kap * s_lambda(ss, uu) * ee * (part.high() - gain).cut(0.0, np.inf).sq()
    # (up)
    active, speed = drop.hi > 0, np.maximum(uu.hi, u_plus.hi)
    allowed = speed < 0.995
    drop = drop * s_lambda(ss, Iv(np.where(allowed, speed, 0.0)))
    up = np.where(active & ~allowed, -np.inf, np.where(active, (first + ratio(3, 5) * q2_low - drop.high()).lo, (first + ratio(3, 5) * q2_low).lo))
    # (down)
    room = (ratio(3, 5) - kk).low()
    good = room.lo >= 0
    down = np.where(good, (first + room.cut(0.0, np.inf) * q2_low).lo, -np.inf)
    if region != "III":                                          # room < 0: an upper bound of q2 is needed, which exists only for u > 0
        known = ~good & (uu.lo > 0)
        safe_u = Iv(np.where(known, uu.lo, 1.0))
        q2_top = (more["w"] * more["rate"]).high() * (rr.high() / safe_u).sq()
        down = np.where(known, (first + room * q2_top.high()).lo, down)
    return up, down


# ---------------------------------------------------------------- the proof
def start_box(region):
    first, second = {"I": (1.0, 2.0), "II": (0.5, 32.0), "III": (1 / 32, 1.0)}[region]
    return np.zeros((3, 1)), np.array([[first], [second], [U_TOP]])


def check(region, low, high):
    """True where both inequalities are proved, and True where the box lies outside the region."""
    done = np.zeros(low.shape[1], bool)
    if region == "II":
        done = below(low[0] * low[1]) > 1                         # s = eta x > 1 on the whole box
        s_low, s_top = low[0] * low[1], high[0] * high[1]
    else:
        s_low, s_top = (low[0], high[0]) if region == "I" else (low[1], high[1])
    ready = ~done & ~((s_low < 0.25) & (s_top > 0.75))            # on wider boxes N could touch zero: bisect them first
    if ready.any():
        up, down = margins(region, [Iv(low[axis, ready], high[axis, ready]) for axis in range(3)])
        done[ready] = (up > 0) & (down > 0)
    return done


def prove(region, batch=100000, limit=20_000_000):
    begin = time.time()
    low, high = start_box(region)
    width, total = high - low, 0
    while low.shape[1]:
        total += low.shape[1]
        if total > limit:
            raise SystemExit(f"FAILED: region {region}, more than {limit} boxes, for example {low[:, 0]} to {high[:, 0]}")
        left = ~np.concatenate([check(region, low[:, at:at + batch], high[:, at:at + batch]) for at in range(0, low.shape[1], batch)])
        low, high = low[:, left], high[:, left]
        side, column = ((high - low) / width).argmax(0), np.arange(low.shape[1])
        middle = (low[side, column] + high[side, column]) / 2
        if np.any((middle <= low[side, column]) | (middle >= high[side, column])):
            raise SystemExit(f"FAILED: region {region}, a box cannot be divided")
        upper_low, lower_high = low.copy(), high.copy()
        upper_low[side, column], lower_high[side, column] = middle, middle
        low, high = np.concatenate([low, upper_low], axis=1), np.concatenate([lower_high, high], axis=1)
    print(f"proved: region {region:3s} {total} boxes, {time.time() - begin:.0f} s", flush=True)
    return total


def main():
    if sys.argv[1:] == ["all"]:
        total = sum(prove(region) for region in ("I", "II", "III"))
        print(f"proved: the inequality on all three regions, {total} boxes")
    elif len(sys.argv) == 2 and sys.argv[1] in ("I", "II", "III"):
        prove(sys.argv[1])
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main()
