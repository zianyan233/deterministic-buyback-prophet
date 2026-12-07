"""Exact arithmetic checks for the linear-cancellation prophet inequalities."""

from dataclasses import dataclass
from fractions import Fraction as F
from functools import cache
from itertools import combinations, permutations, product
from math import prod


def bernoulli(level, probability):
    return ((F(0), 1 - probability), (F(level), F(probability)))


def sure(value):
    return ((F(value), F(1)),)


def mean(law, payoff):
    return sum(p * payoff(x) for x, p in law)


def prophet(laws):
    return sum(prod(p for x, p in draw) * max(x for x, p in draw)
               for draw in product(*laws))


def step(law, continuation, holding, fee):
    keep = continuation(holding)
    return mean(law, lambda x: max(keep, continuation(x) - fee * holding))


def ordered(laws, fee, holding=F(0)):
    @cache
    def value(i, h):
        if i == len(laws):
            return h
        return step(laws[i], lambda x: value(i + 1, x), h, fee)

    return value(0, holding)


def set_value(laws, fee, random_order):
    @cache
    def value(labels, h):
        if not labels:
            return h
        options = []
        for i in labels:
            rest = tuple(j for j in labels if j != i)
            options.append(step(laws[i], lambda x: value(rest, x), h, fee))
        return sum(options) / len(options) if random_order else min(options)

    return value(tuple(range(len(laws))), F(0))


def split_offers(law):
    offers = []
    cdf = F(0)
    for level, mass in sorted(law):
        cdf += mass
        if level > 0 and mass > 0:
            offers.append((level, mass / cdf))
    assert cdf == 1
    return offers


def check_potential():
    laws = (
        ((F(0), F(1, 4)), (F(1), F(1, 2)), (F(5), F(1, 4))),
        ((F(2), F(2, 3)), (F(4), F(1, 3))),
        bernoulli(6, F(2, 7)),
        bernoulli(3, F(3, 5)),
    )
    fee = F(1, 3)
    labels = tuple(range(len(laws)))

    @cache
    def virtual(subset, h):
        levels = sorted(pair for i in subset for pair in split_offers(laws[i]))
        return ordered(tuple(bernoulli(x, p) for x, p in levels), fee, h)

    checks = 0
    for size in range(1, len(labels) + 1):
        for subset in combinations(labels, size):
            for i in subset:
                rest = tuple(j for j in subset if j != i)
                for h in (F(0), F(1, 2), F(1), F(2), F(4), F(7)):
                    assert virtual(subset, h) <= step(laws[i], lambda x: virtual(rest, x), h, fee)
                    checks += 1

    # Play the deterministic comparison based on the *remaining* virtual list.
    def play(order):
        @cache
        def value(t, h):
            if t == len(order):
                return h
            i = order[t]
            rest = tuple(sorted(order[t + 1:]))
            keep = virtual(rest, h)

            def action(x):
                if virtual(rest, x) - fee * h > keep:
                    return value(t + 1, x) - fee * h
                return value(t + 1, h)

            return mean(laws[i], action)

        return value(0, F(0))

    baseline = virtual(labels, F(0))
    worst = min(play(order) for order in permutations(labels))
    robust = set_value(laws, fee, False)
    random = set_value(laws, fee, True)
    optimum_average = sum(ordered(order, fee) for order in permutations(laws)) / 24
    assert baseline <= worst and baseline <= robust <= random <= optimum_average
    print(f"Sorted potential: {checks} Bellman inequalities; all 24 permutations checked")
    print(f"virtual={baseline}  worst policy return={worst}  robust={robust}  random={random}")


def check_small_horizons():
    for fee in (F(0), F(1, 20), F(1, 5), F(1), F(7)):
        r = 1 + fee
        g = r / (1 + 2 * fee)
        laws = (sure(1), bernoulli(r, 1 / r))
        assert ordered(laws, fee) / prophet(laws) == g
        for z in (F(0), F(1), r, r + 1):
            assert g * max(1, z - fee) + (1 - g) * z >= g * max(1, z)
        assert set_value(laws, fee, True) / prophet(laws) == (1 + g) / 2
    print("Two arrivals: primal/dual endpoints and random-order witness verified")

    for t in (F(1, 9), F(1, 3), F(1, 2), F(4, 5)):
        fee = 2 * t*t / (1 + t*t)
        radical = 2 * t / (1 + t*t)
        r = 1 + fee
        b = (fee + 2 + radical) / 2
        p = 1 / b
        q = (b - r) / (r * (b - 1))
        g = r * (1 + radical) / (1 + 3 * fee + r * radical)
        laws = (sure(1), bernoulli(b, p), bernoulli(r * b, q))
        assert 2*b*b - 2*(fee + 2)*b + fee*fee + fee + 2 == 0
        assert ordered(laws, fee) == b - fee
        assert ordered(laws, fee) / prophet(laws) == g
        dual_den = 7*t**4 + 6*t**3 + 8*t*t + 2*t + 1
        weight = (5*t**4 + 2*t*t + 1) / dual_den
        assert 1-weight == 2*t*(1+t)**3/dual_den
        for z in (F(0), r, r*b):
            from_empty = (1-p)*z + p*max(b, z-fee*b)
            from_one = (1-p)*max(1, z-fee) + p*(max(b, z-fee*b)-fee)
            benchmark = (1-p)*max(1, z) + p*max(b, z)
            surplus = (1-weight)*from_empty + weight*from_one - g*benchmark
            interior = 2*t*t*(t+1)**3*(3*t*t+1) / ((t*t+1)*(2*t*t+t+1)*dual_den)
            assert surplus == (interior if z == r else 0)
        print(f"Three arrivals: f={fee}  level={b}  p={p}  q={q}  ratio={g}")

    fee, b, p, q = F(1, 5), F(7, 5), F(5, 7), F(5, 12)
    r = 1 + fee
    dual = (0, F(16, 29), 0, F(13, 29))
    assert sum(dual) == 1 and min(dual) >= 0
    raw_rows = [[] for _ in dual]
    coverage = []
    benchmarks = []
    for z in (0, r, r * b):
        k1 = max(1, z - fee)
        kb = max(b, z - fee*b)
        column = (z, (1-p)*z + p*kb, k1, (1-p)*k1 + p*(kb-fee))
        benchmark = (1-p)*max(1, z) + p*max(b, z)
        coverage.append(sum(w*x for w, x in zip(dual, column)) / benchmark)
        benchmarks.append(benchmark)
        for row, x in zip(raw_rows, column):
            row.append(x)
    primal = (1-q, 0, q)
    benchmark = sum(w*x for w, x in zip(primal, benchmarks))
    ratios = [sum(w*x for w, x in zip(primal, row)) / benchmark for row in raw_rows]
    assert min(coverage) == max(ratios) == F(24, 29)
    print("Three-column LP: dual coverage " + " ".join(map(str, coverage)))
    print("Three-column LP: primal row ratios " + " ".join(map(str, ratios)))


# Polynomials in ascending degree. Only exact arithmetic is used.
def trim(coefficients):
    result = list(coefficients)
    while result and result[-1] == 0:
        result.pop()
    return result


def add(*terms):
    result = [0] * max(map(len, terms))
    for term in terms:
        for i, coefficient in enumerate(term):
            result[i] += coefficient
    return trim(result)


def scale(poly, scalar):
    return trim([coefficient * scalar for coefficient in poly])


def mul(*terms):
    result = [1]
    for term in terms:
        if not term:
            return []
        combined = [0] * (len(result) + len(term) - 1)
        for i, a in enumerate(result):
            for j, b in enumerate(term):
                combined[i + j] += a*b
        result = combined
    return trim(result)


def power(poly, exponent):
    return mul(*([poly] * exponent))


def evaluate(poly, x):
    result = F(0)
    for coefficient in reversed(poly):
        result = result * x + coefficient
    return result


def remainder(poly, divisor):
    while len(poly) >= len(divisor):
        degree = len(poly) - len(divisor)
        factor = F(poly[-1], divisor[-1])
        poly = add(poly, [0] * degree + scale(divisor, -factor))
    return poly


@dataclass(frozen=True)
class Interval:
    lo: F
    hi: F

    def __post_init__(self):
        assert self.lo <= self.hi

    def __add__(self, other):
        other = enclosure(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __mul__(self, other):
        other = enclosure(other)
        endpoints = [x*y for x in (self.lo, self.hi) for y in (other.lo, other.hi)]
        return Interval(min(endpoints), max(endpoints))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = enclosure(other)
        assert other.lo * other.hi > 0
        return self * Interval(1 / other.hi, 1 / other.lo)


def enclosure(x):
    return x if isinstance(x, Interval) else Interval(F(x), F(x))


def check_quintic():
    quintic = [-25000, 302500, -1398750, 3013125, -2997360, 1108661]
    g = Interval(F("0.80476256"), F("0.80476258"))
    derivative = [i * quintic[i] for i in range(1, len(quintic))]
    assert evaluate(quintic, g.lo) * evaluate(quintic, g.hi) < 0
    derivative_bound = evaluate(derivative, g)
    assert derivative_bound.lo * derivative_bound.hi > 0

    c = F(1, 5)
    d = 1 - c
    A = [0, c]
    L = [1-3*c, 2*c*c-1]
    h = [c*d, -c*d*(1+c)]
    E = [0, c**3*d, c**3*d*d]
    sn = [-1600, 5780, -4272]
    sd = [500, -1100, 1205]
    first = add(scale(mul(A, sn, sn), 3), mul(L, sn, sd), scale(mul(h, sd, sd), -1))
    expr = add(scale(mul(A, sn), 2), mul(L, sd))
    second = add(mul(sn, expr, expr), scale(mul(E, sd, sd, sd), -1))
    assert remainder(first, quintic) == remainder(second, quintic) == []
    s = evaluate(sn, g) / evaluate(sd, g)
    b = c + s
    a_squared = c * (1 + g*d) * s / (g*d)
    assert s.lo > 0 and evaluate(h, g).lo > 0
    assert (2*evaluate(A, g)*s + evaluate(L, g)).hi < 0
    assert c*c < a_squared.lo <= a_squared.hi < b.lo**2 and b.hi < 1
    assert 3*F(19, 25)-2+(1-F(19, 25))**2/F(3, 4) == F(223, 625) < 2*c
    assert -18328 < derivative_bound.lo <= derivative_bound.hi < -18326
    assert F("0.72069") < s.lo <= s.hi < F("0.72070")
    assert F("0.36802") < a_squared.lo <= a_squared.hi < F("0.36803")
    assert 395 < evaluate(sd, g).lo <= evaluate(sd, g).hi < 396
    constant = evaluate(h, g)
    linear = 2*evaluate(A, g)*s + evaluate(L, g)
    assert F("0.00548") < constant.lo <= constant.hi < F("0.00549")
    assert F("-0.109") < linear.lo <= linear.hi < F("-0.108")
    print("f=1/4 quintic: one root in (0.80476256, 0.80476258)")
    print("Four-arrival certificate: both remainders zero; double root and attaining knots feasible")

    fee = c/d
    for a, b in ((F(2, 5), F(3, 5)), (F(3, 5), F(23, 25)), (F(1), F(1))):
        knots = (c, a, b, F(1))
        levels = [F(1)]
        for knot in reversed(knots[1:]):
            levels.insert(0, levels[0] * (1-c/knot))
        previous_knots = (0,) + knots[:-1]
        laws = tuple(bernoulli(x, (k-k0)/k) for x, k, k0 in zip(levels, knots, previous_knots))
        P = (1-3*c)*a*b + c*c*b + 2*c*c*a - c**3
        Q = a*b*(1-c*b) - d*c*c*b - d*c*a*a + d*c**3
        assert P == a*b*ordered(laws, fee)
        assert Q == a*b*prophet(laws)


def threshold_reward(laws, fee, threshold):
    total = 0
    for outcomes in product(*laws):
        holding = F(0)
        cost = F(0)
        for x, _ in outcomes:
            if x > 0 and (x >= threshold if not holding else x > (1+fee)*holding):
                cost += fee * holding
                holding = x
        total += prod(p for _, p in outcomes) * (holding - cost)
    return total


def check_thresholds():
    h, p, q = F(201, 100), F(3, 7), F(1, 8)
    laws = (sure(1), bernoulli(h, p), bernoulli(h*h, q))
    best = max(threshold_reward(laws, 1, t) for t in (1, h, h*h, h*h+1))
    ratio = best / prophet(laws)
    assert ratio == F(644607, 984907) < F(2, 3)
    assert (1+q/(1-q)) / (F(3, 2)+2*q) == F(32, 49)
    P = [1, -6, 15, -52, 59, -78, 45]
    transformed = add(*(scale(mul(power([1, 3], i), power([3, 3], 6-i)), -k)
                        for i, k in enumerate(P)))
    assert transformed == [576, 7488, 34704, 81216, 101088, 62208, 11664]
    print(f"Greedy entry threshold: f=1 rational witness {ratio}; limiting bound 32/49")
    print("Threshold separation: seven strictly positive transformed coefficients")


def check_crossing_laws():
    checks = 0
    for fee, x in product((F(1, 20), F(1, 3), F(1), F(7)), (F(1, 7), F(1), F(3))):
        r = 1 + fee
        b = 1 + x
        K = fee + r*x
        t = fee*b / K
        p = 1 / (1 + min(x, fee))
        laws = (bernoulli(b, p), ((F(1), t), (r*b, 1-t)))
        benchmark = prophet(laws)
        regret_sum = 2*(benchmark-set_value(laws, fee, True))
        residual = fee*benchmark - (1+2*fee)*regret_sum
        if x <= fee:
            expected = fee * (r*(x*x-x) + fee) / K
        else:
            expected = fee**2 * b * (r*x-fee) / (r*K)
        assert residual == expected >= 0
        checks += 1
    print(f"Uniform random order: {checks} exact crossing-law residuals; sharp ratio (2+3f)/(2+4f)")


def check_record_counts():
    for n in (2, 3, 4):
        counts = []
        for order in permutations(range(1, n+1)):
            best = 0
            count = 0
            for value in order:
                if value > best:
                    count += 1
                    best = value
            counts.append(count-1)
        coefficient = F(sum(counts), len(counts))
        assert coefficient == sum(F(1, j) for j in range(2, n+1))
        v = F(1, 11)
        c = v**(n-1)
        fee = c/(1-c)
        knots = [v**(n-i) for i in range(1, n+1)]
        levels = [F(1)]
        for knot in reversed(knots[1:]):
            levels.insert(0, levels[0] * (1-c/knot))
        laws = tuple(bernoulli(x, (k-old)/k) for x, k, old in zip(levels, knots, [0]+knots[:-1]))
        assert 0 <= 1 - prophet(laws) <= (n-1)*c*v
        assert ordered(laws, fee) == 1-fee*sum(levels[:-1])
        print(f"First-order loss: n={n}  worst order={n-1}  IID/random order={coefficient}")


def check_quadratic_knots():
    for m in range(2, 21):
        c = F(1, m*m)
        fee = c / (1-c)
        knots = [F(i*i, m*m) for i in range(1, m+1)]
        levels = [F((m+1)*i, m*(i+1)) for i in range(1, m+1)]
        weights = [k-prev for k, prev in zip(knots, [0]+knots[:-1])]
        benchmark = sum(w*x for w, x in zip(weights, levels))
        net = 1 - fee * sum(levels[:-1])
        harmonic = sum(F(1, i) for i in range(1, m+1))
        moment = sum(w*x/k for w, x, k in zip(weights, levels, knots))
        assert moment == F(m+1, m) * (2*harmonic-3+F(3, m+1))
        assert benchmark-net == fee*(moment-benchmark)
        assert moment <= benchmark*sum(w/k for w, k in zip(weights, knots))
        assert (1-net/benchmark)/fee >= 2*harmonic-4
        for i in range(1, m):
            assert levels[i-1] == levels[i]*(1-c/knots[i])
    print("Quadratic-knot family: exact harmonic identity, covariance bound and costs for m=2..20")


def check_iid():
    e = F(1, 4)
    law = ((F(0), e), (F(1), 1-2*e), (F(2), e))
    for n in (2, 3, 4):
        laws = (law,) * n
        value = 2-(1-e)**(n-1)
        benchmark = 2-(1-e)**n-e**n
        assert ordered(laws, 1) == set_value(laws, 1, True) == value
        assert prophet(laws) == benchmark
        print(f"IID witness: f=1 n={n}  online={value}  prophet={benchmark}  ratio={value/benchmark}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that certificate assertions are checked.")
    check_potential()
    check_small_horizons()
    check_quintic()
    check_thresholds()
    check_crossing_laws()
    check_record_counts()
    check_quadratic_knots()
    check_iid()
