"""Independent checks for the hypercube research note. Python 3.10+, stdlib.

Run python3 verify.py. Uses integer bit sets for the finite game, and
rational bounds for logarithms. No network, solver or external files.
This is a finite check, not a formalization of the general proofs.
"""
from functools import lru_cache
from fractions import Fraction as Q
from itertools import combinations


def require(b, msg):
    if not b:
        raise AssertionError(msg)


def levels(m):
    """0-based implementation of the two halves of the antichain."""
    h = m // 2
    low = {}
    for r in range(3, h + 1):
        if r == 3:
            seq = ((0, i, j) for i, j in combinations(range(1, m), 2)
                   if h == 3 or i <= 2)
        elif r < h:
            seq = ((0, r-1) + tail for tail in combinations(range(r, m), r-2))
        else:
            seq = ((0,) + tail for tail in combinations(range(r-1, m), r-1))
        low[r] = []
        for a in seq:
            low[r].append(sum(1 << i for i in a))
            if len(low[r]) == m + 2:
                break
        require(len(low[r]) == m+2, ('short level', m, r))
    full = (1 << m)-1
    return {r: low[r] if r <= h else [full ^ a for a in low[m-r]]
            for r in range(3, m-2)}


def check_levels(m):
    family = levels(m)
    prior = []
    for r, layer in family.items():
        require(len(set(layer)) == m+2, ('duplicates', m, r))
        for a in layer:
            require(a < 1 << m and a.bit_count() == r, ('rank', m, r, a))
            require(all((a & v) != v for v in prior), ('containment', m, r, a))
        prior.extend(layer)


def check_upper(n):
    """All legal triples of further sources, up to coordinate permutation.
    A survivor outside the top two levels is already impossible. If a source
    has weight > i+1 it reaches both levels by n-1. Canonicalize a2, then
    a3 under the stabilizer of a2. Enumerate every a4, no other pruning.
    """
    top = (1 << n)-1
    def of_weight(r):
        return [sum(1 << i for i in t) for t in combinations(range(n), r)]
    def far(v, sources, deadline):
        return all((v ^ u).bit_count() > deadline-i
                   for i, u in enumerate(sources, 1))
    late = [top] + [top ^ v for v in of_weight(1)]
    penult = late + [top ^ v for v in of_weight(2)]
    fours = of_weight(4) + of_weight(5)
    count = pairs = 0
    for r in (2, 3):
        a2 = (1 << r)-1
        for w in (3, 4):
            for overlap in range(min(r,w)+1):
                if w-overlap > n-r:
                    continue
                a3 = ((1 << overlap)-1) | (((1 << (w-overlap))-1) << r)
                if not far(a3, [0,a2], 3):
                    continue
                for a4 in fours:
                    if not far(a4, [0,a2,a3], 4):
                        continue
                    count += 1
                    early = [0, a2, a3, a4]
                    live = [v for v in late if far(v, early, n-1)]
                    require(len(live) <= 2, ('too many', n, early, live))
                    if len(live) == 2:
                        pairs += 1
                        bad = [u for u in penult if far(u, early, n-2)
                               and all((u ^ v).bit_count() > 1 for v in live)]
                        require(len(bad) <= 1, ('bad replies', n, early, live, bad))
    require(pairs > 0, ('no two-survivor tests', n))
    return count, pairs


def check_strategy(n, k):
    """Traverse all eligible replies to the proposed lower-bound strategy.
    Bit j of a state records whether vertex j is present. Fire spreads by
    explicit neighbor moves. The first ignition is translated to vertex 0.
    """
    size = 1 << n
    def mask(menu):
        return sum(1 << v for v in menu)
    def vertices(bits):
        while bits:
            v = bits & -bits
            yield v.bit_length()-1
            bits -= v
    units = [1 << i for i in range(n)]
    one_masks = [mask(v for v in range(size) if v & bit) for bit in units]
    def spread(burned):
        result = burned
        for bit, ones in zip(units, one_masks):
            result |= ((burned & ones) >> bit) | ((burned & ~ones) << bit)
        return result
    balls = [spread(1 << v) for v in range(size)]
    ant = levels(n-1)
    @lru_cache(None)
    def scheduled(t, pivot):
        if t == n-3:
            return mask((size-1) ^ i ^ j for i,j in list(combinations(units,2))[:k])
        left = pivot - 1
        return mask((a & left) | ((a & ~left) << 1) for a in ant[t][:k])
    def play(t, burned, shown, pivot):
        burned = spread(burned)
        if t == 2:
            fresh_pairs = [i ^ j for i,j in combinations(units,2)
                           if not ((shown | burned) >> (i ^ j)) & 1]
            menu = mask(fresh_pairs[:k])
        else:
            menu = scheduled(t, pivot)
        require(menu.bit_count() == k and not (menu & (burned | shown)),
                ('illegal menu', n, k, t, pivot))
        shown |= menu
        if t == n-3:
            # At the last menu in this recursion, one more spread reaches
            # exactly the union of the current spread and the chosen ball.
            # Check every choice separately, sharing the common spread.
            base = spread(burned)
            count = 0
            for v in vertices(shown & ~burned):
                require((base | balls[v]).bit_count() <= size-2, ('finish', n, k, v))
                count += 1
            require(count > 0, ('no penultimate choices', n, k))
            return count
        leaves = 0
        for v in vertices(shown & ~burned):
            if t == 2:
                require(v.bit_count() == 2, ('not a pair', v))
            leaves += play(t+1, burned | (1 << v), shown, v & -v if t == 2 else pivot)
        require(leaves > 0, ('empty branch', n, k, t))
        return leaves
    opening = [0] + units[:k-1]
    return sum(play(2, 1, mask(v ^ first for v in opening), 0) for first in opening)


def log_bounds(x):
    """Enclose ln(x) using 32 terms after dyadic reduction."""
    def reduced(u):
        z = (u-1)/(u+1)
        s = 2*sum(z**i/i for i in range(1,64,2))
        return s, s + 2*z**65/(65*(1-z*z))
    e = 0
    while x < 1:
        x *= 2
        e -= 1
    while x > 2:
        x /= 2
        e += 1
    lo,hi = reduced(x)
    a,b = reduced(Q(2))
    return lo + min(e*a,e*b), hi + max(e*a,e*b)


def root_sign(t):
    # Sign of 2 ln(2) times [g(t) - (1+t-t^2)/2].
    a,b = log_bounds(1+t)
    c,d = log_bounds(1-t)
    e,f = log_bounds(Q(2))
    den = 1+t-t*t
    lo = (1+t)*a + (1-t)*c - den*f
    hi = (1+t)*b + (1-t)*d - den*e
    return 1 if lo > 0 else -1 if hi < 0 else 0


def check_constant():
    lo = Q('0.82512750715789758039')
    hi = Q('0.82512750715789758040')
    require(root_sign(lo) == -1 and root_sign(hi) == 1, 'root bracket')
    require(root_sign(Q(5,6)) == 1, 'half-rate regime')
    def value(t):
        return (1 + t/(1+t-t*t))/2
    a, b = '0.86054059282991929', '0.86054059282991930'
    require(Q(a) < value(lo) < value(hi) < Q(b), 'value bracket')
    print(a, '< F(1/2) <', b)



# A second verification of the optimization, using rational supporting
# lines. The decimal seeds below are witnesses only. All their required
# properties are checked, so no trust in their discovery method is needed.
WITNESSES = [
    ('.25', '0.94169361695819927',
     '9500230845764686895133651 9298587037074186660820409 9255320491848400530652603 '
     '4686545636006221123214377 6748861219298834479000788 12747839603098075173679532 '
     '9202324685917958692886041 3963175103184539140626645'),
    ('.5', '0.86054059282991929',
     '8739027355221251493530516 8251275071578975803967576 8251275071578975803967576 '
     '0 0 18015638802110924024416427 '
     '15525915152757368211722187 4877184936130482487702552'),
    ('.75', '0.75511711046882897',
     '8108392392623092647886835 6292668092899182467205414 6292668092899182467205414 '
     '0 0 28407193074672077967323350 '
     '32494010269512263305256670 5892646677917815086152716'),
    ('.9', '0.66462401821150907',
     '8053561075906436305697970 4088229210901724657820905 4088229210901724657820905 '
     '0 0 47242716951208288593713338 '
     '81944120395369771374239619 6526401161669677843148227'),
]


@lru_cache(None)
def entropy_tangent(x):
    """Lower/upper bounds on g(x) and the slope of g(sqrt(s)) at s=x^2."""
    two_lo, two_hi = log_bounds(Q(2))
    if x == 0:
        return Q(0), Q(0), 1/(2*two_hi), 1/(2*two_lo)
    a,b = log_bounds(1+x)
    c,d = log_bounds(1-x)
    lo = ((1+x)*a+(1-x)*c)/(2*two_hi)
    hi = ((1+x)*b+(1-x)*d)/(2*two_lo)
    require(lo > 0, 'positive log numerator')
    return lo, hi, (a-d)/(4*x*two_hi), (b-c)/(4*x*two_lo)


def check_enclosure(rate, decimal, seeds):
    h, e = Q(rate), 1-Q(rate)
    p,A,B,C,D,R,L,M = [Q(int(v),10**25) for v in seeds.split()]
    require(all(0 <= z < 1 for z in (p,A,B,C,D)) and min(A,B,R,L,M)>0, 'domain')
    # A slight contraction ensures strict feasibility despite rounding.
    a,b,c,d = (x*(1-Q(1,10**22)) for x in (A,B,C,D))
    for x,y in [(a,c),(b,d)]:
        require(p*entropy_tangent(x)[1]+(1-p)*entropy_tangent(y)[1] <= e, 'budget')
    lower = (1 + min(p*a,1-p+p*a*b+(1-p)*c*d))/2

    def penalty_bound(x, coefficient, multiplier):
        # Upper bound on coefficient*v^2 - multiplier*g(v), 0 <= v <= 1.
        g_lo,_,s_lo,s_hi = entropy_tangent(x)
        return multiplier*(s_hi*x*x-g_lo) + max(0,coefficient-multiplier*s_lo)
    ratio = D/C if C else Q(2)
    # R*v <= R*(A+v^2/A)/2.  v*w <= (r*v^2+w^2/r)/2.
    cap1 = (R*A/2 + penalty_bound(A,(R+B)/(2*A),L)
            + penalty_bound(B,A/(2*B),M))
    cap0 = (1 + penalty_bound(C,ratio/2,L)
            + penalty_bound(D,1/(2*ratio),M))
    upper = (1 + (max(cap1,cap0)+(L+M)*e)/(1+R))/2
    left = Q(decimal)
    require(left < lower <= upper < left+Q(1,10**17), ('enclosure', rate))
    print(f'F({h}) certified in ({decimal}, {decimal[:-2]}{int(decimal[-2:])+1:02d})')


if __name__ == '__main__':
    total = 0
    for witness in WITNESSES:
        check_enclosure(*witness)
    for m in range(6, 41):
        check_levels(m)
    print('Antichains verified for ground-set sizes 6 through 40.')
    for n in range(7,11):
        count, pairs = check_upper(n)
        print(f'n={n}: {count} upper-bound histories after symmetry, {pairs} with two survivors')
        for k in range(2,n+2):
            leaves = check_strategy(n,k)
            require(leaves == (k+2*(k-1)**2)*k**(n-5), ('branch count', n, k))
            total += leaves
            print(f'  k={k}: {leaves} reply histories checked, time = {n-1}')
    require(total == 68207808, 'total')
    print(f'{total:,} lower-strategy histories checked.')
    check_constant()
    print('All checks passed.')
