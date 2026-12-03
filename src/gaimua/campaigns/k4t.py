"""Campaign K4-T: certified values of Weil's quadratic functional on a declared family of test functions (M2.6).

The functional, in the multiplicative unitary normalisation of Connes and Consani (functions of u = log x, the Haar
measure du) [Ext:ConnesConsani2021], with the archimedean constant log(4 pi) + gamma of Bombieri [Ext:Bombieri2000]:

    Psi(F)  = W0(F) - W_R(F) - sum_p W_p(F),
    W0(F)   = int F(u) (e^{u/2} + e^{-u/2}) du,
    W_p(F)  = log p sum_{m >= 1} p^{-m/2} (F(m log p) + F(-m log p)),
    W_R(F)  = (log(4 pi) + gamma) F(0) + int_0^inf (F(u) + F(-u) - 2 e^{-u/2} F(0)) e^{u/2} / (e^u - e^{-u}) du,

and Weil's criterion: the Riemann hypothesis holds exactly when Psi(phi * phi~) >= 0 for every compactly supported
phi, where (phi * phi~)(u) = int phi(v) phi(v - u) dv for real phi.

The declared family (status S: our compactly supported reading of item 6 of the external note, in the unitary
variable F = x^{1/2} f, truncated at x = X^{-2}): with l = log X,

    phi_{X,eta} = phi1 + X^eta phi2,  phi1(u) = e^{u/2} 1_{[-2l, 0]}(u),  phi2(u) = e^{u/2} 1_{[-2l, -l]}(u).

Psi(phi * phi~) is the quadratic form a11 + 2 c a12 + c^2 a22 in c = X^eta, with a_ij = Psi(phi_i * phi_j~). For step
functions of this kind every term has a closed form: on each piece the cross-correlation is A e^{-u/2} + B e^{u/2}
with A, B rational when X is an integer, so W0 and W_R are rational combinations of l, of log(4 pi) + gamma and of
logarithms of rationals, and W_p is a finite sum of rationals times log p. The transcendental constants are enclosed
by Arb ball arithmetic (python-flint): the values are rigorous enclosures computed outside the kernel (computation
mode 3, evidential grade M, licence S0; the tool is listed in the trusted-base inventory of the ledger).

zeros_check is an independent check of the normalisation, not a certificate: where the hypothesis holds the explicit
formula gives Psi(phi * phi~) = sum over the zeros rho = 1/2 + i t of |phi_hat(t)|^2, compared with a partial sum over
the first zeros and an estimate of the tail.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from itertools import pairwise
from typing import Any, Final

from gaimua.trace import implements

PREC: Final = 192
GRID_X: Final = (10, 100, 1000)
GRID_ETA: Final = (Fraction(0), Fraction(1, 10), Fraction(1, 5), Fraction(3, 10), Fraction(2, 5), Fraction(1, 2))
TOOL: Final = "python-flint 0.9 (FLINT / Arb ball arithmetic), outside the kernel: computation mode 3"
PHI1: Final = (-2, 0)
PHI2: Final = (-2, -1)


def _flint() -> Any:
    import flint  # noqa: PLC0415 (optional dependency group `campaigns`; the core never imports it)

    flint.ctx.prec = PREC
    return flint


@dataclass(frozen=True, slots=True)
class Piece:
    """On [s l, t l] the cross-correlation is K(u) = alpha e^{-u/2} + beta e^{u/2}, alpha and beta rational."""

    s: int
    t: int
    alpha: Fraction
    beta: Fraction


def cross(X: int, f: tuple[int, int], g: tuple[int, int]) -> list[Piece]:  # noqa: N803
    """The pieces of K(u) = int f(v) g(v - u) dv = e^{-u/2} (e^{min(b, d+u)} - e^{max(a, c+u)})_+.

    Here f = e^{v/2} 1_{[a l, b l]} and g = e^{v/2} 1_{[c l, d l]}, with integer endpoints in units of l = log X.
    """
    a, b = f
    c, d = g
    brk = sorted({a - d, b - c, a - c, b - d})
    x = Fraction(X)
    out: list[Piece] = []
    for s, t in pairwise(brk):
        mid = Fraction(s + t, 2)
        hi_const = b <= d + mid
        lo_const = a >= c + mid
        if (b if hi_const else d + mid) <= (a if lo_const else c + mid):
            continue
        alpha = (x**b if hi_const else Fraction(0)) - (x**a if lo_const else Fraction(0))
        beta = (Fraction(0) if hi_const else x**d) - (Fraction(0) if lo_const else x**c)
        out.append(Piece(s, t, alpha, beta))
    return out


def k_zero(pieces: list[Piece]) -> Fraction:
    """K(0) = alpha + beta on the piece containing 0."""
    for p in pieces:
        if p.s <= 0 <= p.t:
            return p.alpha + p.beta
    return Fraction(0)


def _primes_upto(n: int) -> list[int]:
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(n**0.5) + 1):
        if sieve[i]:
            sieve[i * i :: i] = bytearray(len(sieve[i * i :: i]))
    return [i for i in range(n + 1) if sieve[i]]


def prime_coefficient(X: int, pieces: list[Piece], p: int) -> Fraction:  # noqa: N803
    """sum_m p^{-m/2} (K(m log p) + K(-m log p)), exactly.

    At u = m log p, p^{-m/2} K(u) = alpha p^{-m} + beta; at u = -m log p, p^{-m/2} K(u) = alpha + beta p^{-m}
    (alpha and beta of the piece containing u).
    """
    x = Fraction(X)
    lo = x ** min(pc.s for pc in pieces)
    hi = x ** max(pc.t for pc in pieces)
    total = Fraction(0)
    pm = p
    while pm <= hi or Fraction(1, pm) >= lo:
        for val, sign in ((Fraction(pm), 1), (Fraction(1, pm), -1)):
            for pc in pieces:
                if x**pc.s <= val <= x**pc.t:
                    total += pc.alpha / pm + pc.beta if sign == 1 else pc.alpha + pc.beta / pm
                    break
        pm *= p
    return total


@implements("GM-MCL-030")
def psi(X: int, f: tuple[int, int], g: tuple[int, int]) -> dict[str, Any]:  # noqa: N803
    """Psi(f * g~) as Arb balls: the total and its parts W0, W_R and sum_p W_p."""
    fl = _flint()
    arb = fl.arb
    ell = arb(X).log()
    pieces = cross(X, f, g)
    k0 = k_zero(pieces)

    def q(v: Fraction) -> Any:
        return arb(v.numerator) / v.denominator

    def e(k: int) -> Any:  # e^{k l} = X^k, as an exact ball
        return q(Fraction(X) ** k)

    w0 = arb(0)
    for p in pieces:
        w0 += q(p.alpha + p.beta) * (p.t - p.s) * ell
        w0 += q(p.alpha) * (e(-p.s) - e(-p.t)) + q(p.beta) * (e(p.t) - e(p.s))
    radius = max(max(abs(p.s), abs(p.t)) for p in pieces)
    wp = arb(0)
    for pr in _primes_upto(X**radius):
        coef = prime_coefficient(X, pieces, pr)
        if coef:
            wp += q(coef) * arb(pr).log()
    # W_R: on each piece of G(u) = K(u) + K(-u) = A e^{-u/2} + B e^{u/2} over [0, inf), with w = e^u and C = A - 2K(0),
    # int (C + B w)/(w^2 - 1) dw = ((C + B)/2) log(w - 1) + ((B - C)/2) log(w + 1)
    brk = sorted({abs(p.s) for p in pieces} | {abs(p.t) for p in pieces} | {0})
    wr_int = arb(0)
    for s, t in pairwise(brk):
        mid = Fraction(s + t, 2)
        a_coef = b_coef = Fraction(0)
        for pc in pieces:
            if pc.s <= mid <= pc.t:  # K(u) = alpha e^{-u/2} + beta e^{u/2}
                a_coef += pc.alpha
                b_coef += pc.beta
            if pc.s <= -mid <= pc.t:  # K(-u) = alpha e^{u/2} + beta e^{-u/2}
                a_coef += pc.beta
                b_coef += pc.alpha
        c_coef = a_coef - 2 * k0
        ws, wt = e(s), e(t)
        if s == 0:
            if c_coef + b_coef != 0:
                raise ArithmeticError("K is not continuous at 0: W_R would diverge")
            wr_int += q((b_coef - c_coef) / 2) * ((wt + 1) / (ws + 1)).log()
        else:
            wr_int += q((c_coef + b_coef) / 2) * ((wt - 1) / (ws - 1)).log()
            wr_int += q((b_coef - c_coef) / 2) * ((wt + 1) / (ws + 1)).log()
    w_last = e(brk[-1])
    wr_int -= q(k0) * ((w_last + 1) / (w_last - 1)).log()
    wr = ((4 * arb.pi()).log() + arb.const_euler()) * q(k0) + wr_int
    return {"psi": w0 - wr - wp, "w0": w0, "wr": wr, "wp": wp, "k0": k0, "pieces": len(pieces)}


def gram(X: int) -> dict[str, Any]:  # noqa: N803
    """The Gram entries a11, a12, a22 (a12 symmetrised), with the unsymmetrised cross terms."""
    a12 = psi(X, PHI1, PHI2)["psi"]
    a21 = psi(X, PHI2, PHI1)["psi"]
    return {
        "a11": psi(X, PHI1, PHI1)["psi"],
        "a22": psi(X, PHI2, PHI2)["psi"],
        "a12": (a12 + a21) / 2,
        "a12_raw": a12,
        "a21_raw": a21,
    }


def ball(x: Any) -> dict[str, str]:
    """An Arb ball as its midpoint, radius and outward decimal endpoints."""
    return {
        "mid": x.mid().str(20, radius=False),
        "rad": x.rad().str(3, radius=False),
        "lower": (x.mid() - x.rad()).str(20, radius=False),
        "upper": (x.mid() + x.rad()).str(20, radius=False),
    }


@implements("GM-MCL-030")
def grid() -> list[dict[str, Any]]:
    """Certified values of Psi(phi_{X,eta} * phi_{X,eta}~) on the frozen grid.

    For each X it also certifies that the form is positive definite on the span of phi1 and phi2, which covers every
    coefficient and not only c = X^eta.
    """
    fl = _flint()
    arb = fl.arb
    out: list[dict[str, Any]] = []
    for x_val in GRID_X:
        g = gram(x_val)
        det = g["a11"] * g["a22"] - g["a12"] ** 2
        rows: list[dict[str, Any]] = []
        for eta in GRID_ETA:
            c = (arb(eta.numerator) / eta.denominator * arb(x_val).log()).exp()
            val = g["a11"] + 2 * c * g["a12"] + c * c * g["a22"]
            rows.append(
                {"eta": f"{eta.numerator}/{eta.denominator}", "value": ball(val), "certified_positive": bool(val > 0)}
            )
        out.append(
            {
                "X": x_val,
                "a11": ball(g["a11"]),
                "a12": ball(g["a12"]),
                "a22": ball(g["a22"]),
                "symmetric": bool(abs(g["a12_raw"] - g["a21_raw"]) < arb(10) ** -30),
                "determinant": ball(det),
                "positive_definite": bool(g["a11"] > 0 and det > 0),
                "grid": rows,
            }
        )
    return out


def phi_hat(X: int, coeffs: list[tuple[int, tuple[int, int]]], t: Any) -> Any:  # noqa: N803
    """The transform int phi(v) e^{-i t v} dv, for phi a sum of c e^{v/2} 1_{[a l, b l]}."""
    fl = _flint()
    ell = fl.arb(X).log()
    z = fl.acb(0.5, 0) - fl.acb(0, 1) * t
    out = fl.acb(0)
    for c, (a, b) in coeffs:
        out += c * ((z * (b * ell)).exp() - (z * (a * ell)).exp()) / z
    return out


def zeros_check(X: int, n_zeros: int = 2000) -> dict[str, Any]:  # noqa: N803
    """The partial sum 2 sum_{n <= N} |phi1_hat(gamma_n)|^2 beside Psi(phi1 * phi1~) (a check, not a certificate)."""
    fl = _flint()
    zs = fl.acb.zeta_zeros(1, n_zeros)
    s = fl.arb(0)
    for z in zs:
        s += 2 * abs(phi_hat(X, [(1, PHI1)], z.imag)) ** 2
    big_t = zs[-1].imag
    # |phi1_hat(t)|^2 is about (1 + X^{-2})/t^2 on average and the zeros have density log(t/2 pi)/(2 pi): the tail
    # beyond T is about (1 + X^{-2})(log(T/2 pi) + 1)/(pi T) (an estimate, for the check only)
    tail = (1 + fl.arb(1) / X**2) * ((big_t / (2 * fl.arb.pi())).log() + 1) / (fl.arb.pi() * big_t)
    total = psi(X, PHI1, PHI1)["psi"]
    return {
        "X": X,
        "zeros": n_zeros,
        "partial_sum": ball(s),
        "psi": ball(total),
        "last_zero_height": big_t.str(10, radius=False),
        "tail_estimate": ball(tail),
        "relative_discrepancy": float((total - s - tail).mid() / tail.mid()),
    }
