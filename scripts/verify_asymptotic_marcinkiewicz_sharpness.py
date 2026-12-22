"""Floating-point checks of the statements of the paper.

Usage: python3 scripts/verify_asymptotic_marcinkiewicz_sharpness.py

Only the standard library is needed.  The result is written to
scripts/asymptotic_marcinkiewicz_sharpness_verification.json; the exit status is 1 if a check fails.
The groups sharpness, weak_type, upper_limit and balance contain a control: a variant with a wrong
exponent is evaluated as well and has to behave differently.
None of this is part of a proof.
"""
import json
import math
import random
import sys
from pathlib import Path

INF = math.inf
OUT = Path(__file__).with_name("asymptotic_marcinkiewicz_sharpness_verification.json")
TRIPLES = [(0.3, 0.7, 1.5), (0.5, 1.5, 3.0), (1.0, 2.0, 4.0), (1.5, 2.5, 5.0), (2.0, 3.0, 6.0),
           (0.5, 2.0, INF), (1.0, 2.0, INF), (2.0, 5.0, INF)]


def theta(q, p, r):
    return (p - q) / p if r == INF else (p - q) * (r - p) / (p * (r - q))


def gauge(q, r, u):
    """Measure of {y > 0 : min(y^(-1/q), y^(-1/r)) > 1/u}."""
    if u > 1:
        return u ** q
    return 0.0 if r == INF else u ** r


def model_tail(q, r, atoms, lam):
    """Tail of the model operator for a simple function with (value, measure) pairs."""
    return math.fsum(m * gauge(q, r, v / lam) for v, m in atoms)


def step_atoms(p, b, lo, hi):
    """The step function: value b^m on a set of measure b^(-mp) (1 - b^(-p))."""
    return [(b ** m, b ** (-m * p) * (1 - b ** (-p))) for m in range(lo, hi + 1)]


def split_const(q, p, r, mq, mr):
    if r == INF:
        return mq ** q * p / (p - q) * max(1.0, mr) ** (p - q)
    return mq ** q * p / (p - q) + mr ** r * r / (r - p)


def check_gauge():
    """The formula for the profile against a direct count on a grid."""
    worst = 0.0
    for q, _, r in TRIPLES:
        for u in (0.4, 0.9, 1.0, 1.3, 3.0):
            end = max(gauge(q, r, u), 0.1) * 2
            n = 20000
            hits = 0
            for i in range(n):
                y = (i + 0.5) * end / n
                val = min(y ** (-1 / q), 1.0 if r == INF else y ** (-1 / r))
                hits += val > 1 / u
            worst = max(worst, abs(hits * end / n - gauge(q, r, u)) / end)
    return {"max_relative_error": worst, "ok": worst < 1e-3}


def check_sharpness():
    """Lower bound b^(-theta) at all levels, attained up to a constant, and failure of a larger exponent."""
    rows, ok = [], True
    for q, p, r in TRIPLES:
        th = theta(q, p, r)
        ratios, control = [], []
        for b in (2.0, 8.0, 64.0, 1024.0, 2.0 ** 20):
            span = 6 + int(260 / (min(p - q, (1e9 if r == INF else r - p)) * math.log(b)))
            span = min(span, int(600 / (max(p, 1) * math.log(b))))
            atoms = step_atoms(p, b, -span, span)
            low = INF
            for i in range(400):
                lam = b ** (-1 + (i + 0.5) / 400)
                low = min(low, lam * model_tail(q, r, atoms, lam) ** (1 / p))
            ratios.append(low / b ** (-th))
            control.append(low / b ** (-(th + 0.1)))
        good = min(ratios) >= 1 - 1e-9 and max(ratios) < 50 and control[-1] > control[0] * 1.5
        ok &= good
        rows.append({"q": q, "p": p, "r": "inf" if r == INF else r, "theta": th,
                     "min_over_levels_divided_by_b^-theta": ratios,
                     "the_same_with_theta+0.1": control, "ok": good})
    return {"rows": rows, "ok": ok}


def check_weak_type():
    """Weak type bounds with constant one for random simple functions; exponents outside fail."""
    rnd = random.Random(1)
    worst, outside = 0.0, 0.0
    for q, p, r in TRIPLES:
        for _ in range(200):
            atoms = [(math.exp(rnd.uniform(-4, 4)), math.exp(rnd.uniform(-4, 4))) for _ in range(6)]
            for s in (q, r):
                if s == INF:
                    top = max(v for v, _ in atoms)
                    worst = max(worst, 1.0 + model_tail(q, r, atoms, top))
                    continue
                norm = math.fsum(v ** s * m for v, m in atoms) ** (1 / s)
                for _ in range(20):
                    lam = math.exp(rnd.uniform(-6, 6))
                    worst = max(worst, lam * model_tail(q, r, atoms, lam) ** (1 / s) / norm)
        s = 0.7 * q
        lam = 1e-6
        outside = max(outside, lam * model_tail(q, r, [(1.0, 1.0)], lam) ** (1 / s))
    return {"max_quotient": worst, "control_exponent_below_q": outside,
            "ok": worst <= 1 + 1e-9 and outside > 10}


def check_upper_limit():
    """The upper limit at zero for f = H on (0,1] and x^(-1/p) for x > 1.

    The weak quasi-norm of f is H and the upper limit at zero is 1.  The upper limit of the model
    operator must not depend on H; a bound with an exponent below one would allow growth in H."""
    rows, ok = [], True
    for q, p, r in TRIPLES:
        limits, allowed = [], []
        big = (p - q) / p if r == INF else (p - q) * r / (p * (r - q))
        for h in (1e1, 1e3, 1e5):
            lam = (1e-6 / h ** q) ** (1 / (p - q))
            top = -p * math.log(lam)
            end = top if r == INF else top + 40 / (r / p - 1)
            n = 200000
            ds = end / n
            integral = math.fsum(math.exp(s) * gauge(q, r, math.exp(-s / p) / lam) * lam ** p * ds
                                 for s in ((i + 0.5) * ds for i in range(n)))
            limits.append((lam ** p * gauge(q, r, h / lam) + integral) ** (1 / p))
            allowed.append(h ** (1 - big))
        exact = (p / (p - q) + (0 if r == INF else p / (r - p))) ** (1 / p)
        bound = 2 * split_const(q, p, r, 1, 1) ** (1 / p)
        good = (max(abs(c / exact - 1) for c in limits) < 1e-2 and max(limits) <= bound
                and allowed[-1] > 2 * allowed[0])
        ok &= good
        rows.append({"q": q, "p": p, "r": "inf" if r == INF else r, "upper_limit": limits,
                     "exact": exact, "constant_of_theorem": bound,
                     "growth_allowed_by_exponent_below_one": allowed, "ok": good})
    return {"rows": rows, "ok": ok}


def check_truncation_identity():
    """Balance of the three terms for the chosen parameters."""
    rnd = random.Random(2)
    worst, control = 0.0, 0.0
    for q, p, r in TRIPLES:
        for _ in range(100):
            n = math.exp(rnd.uniform(-2, 2))
            l = n * math.exp(-rnd.uniform(0.5, 6))
            mq, mr = rnd.uniform(0.1, 3), rnd.uniform(0.1, 3)
            t = math.exp(rnd.uniform(-2, 2))
            al = 1 / max(1, mr) if r == INF else (l / n) ** ((p - q) / (r - q))
            a, b = al * t, n / l * al * t
            lhs = (mq / t) ** q * (b ** q * a ** -p * l ** p + q / (p - q) * b ** (q - p) * n ** p)
            if r != INF:
                lhs += (mr / t) ** r * r / (r - p) * a ** (r - p) * n ** p
            th = theta(q, p, r)
            rhs = t ** -p * split_const(q, p, r, mq, mr) * (l ** th * n ** (1 - th)) ** p
            bad = t ** -p * split_const(q, p, r, mq, mr) * (l ** (th + .1) * n ** (.9 - th)) ** p
            worst = max(worst, abs(lhs / rhs - 1))
            control = max(control, abs(lhs / bad - 1))
    return {"max_relative_error": worst, "control_wrong_exponent": control,
            "ok": worst < 1e-9 and control > 1e-2}


def check_sequence():
    """Step sequences: number of terms above the levels, with integer base."""
    ok = True
    for base in (2, 3, 7):
        def clog(n):
            k, v = 0, 1
            while v < n:
                k, v = k + 1, v * base
            return k
        for k in range(5):
            ok &= sum(clog(n + 1) <= k for n in range(base ** 5)) == base ** k
    return {"ok": ok}


def main():
    res = {"profile": check_gauge(), "sharpness": check_sharpness(), "weak_type": check_weak_type(),
           "upper_limit": check_upper_limit(), "balance": check_truncation_identity(),
           "step_sequence": check_sequence()}
    res["all_ok"] = all(v["ok"] for v in res.values())
    OUT.write_text(json.dumps(res, indent=1) + "\n")
    print({k: (v["ok"] if isinstance(v, dict) else v) for k, v in res.items()})
    sys.exit(0 if res["all_ok"] else 1)


if __name__ == "__main__":
    main()
