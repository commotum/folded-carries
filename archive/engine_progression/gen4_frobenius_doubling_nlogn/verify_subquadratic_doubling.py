#!/usr/bin/env python3
"""Check Welch's divided-power transfer by Frobenius doubling. Python 3.10+, stdlib.

Run without -O (checks use assertions). See --help for test scopes.
The exponential direct oracle and the subfield orbit oracle are distinct.
"""
import argparse
from functools import lru_cache
from itertools import product
from math import isqrt, lcm
from secrets import randbits


def factors(k):
    ans = []
    p = 2
    while p * p <= k:
        if k % p == 0:
            ans.append(p)
            while k % p == 0:
                k //= p
        p += 1
    if k > 1:
        ans.append(k)
    return ans


def gf_mul(a, b, f):
    n = f.bit_length() - 1
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a >> n:
            a ^= f
    return result


def gf_pow(a, k, f):
    result = 1
    while k:
        if k & 1:
            result = gf_mul(result, a, f)
        a = gf_mul(a, a, f)
        k >>= 1
    return result


def poly_gcd(a, b):
    while b:
        while a.bit_length() >= b.bit_length():
            a ^= b << (a.bit_length() - b.bit_length())
        a, b = b, a
    return a


@lru_cache(None)
def modulus(n):
    """Rabin's irreducibility criterion, trying sparse low remainders first."""
    checkpoints = {n // p for p in factors(n)}
    for low in range(3, 1 << n, 2):
        if low.bit_count() % 2:
            continue
        f = (1 << n) | low
        z = 2
        for i in range(1, n + 1):
            z = gf_mul(z, z, f)
            if i in checkpoints and poly_gcd(z ^ 2, f) != 1:
                break
        else:
            if z == 2:
                return f
    raise ValueError("no irreducible modulus")


class Ring:
    """Fixed precision, carry-free Kronecker packing; word coefficients mod 2 or 8."""

    def __init__(self, n, bits, *, f=None, prime=None):
        self.n, self.bits, self.f, self.prime = n, bits, f, prime
        self.length = prime or n
        self.mod = 1 << bits
        self.digit = self.mod - 1
        self.w = (self.length * self.digit ** 2 + 1).bit_length()
        self.top = self.length * self.w
        self.block = (1 << self.top) - 1
        self.ones = self.block // ((1 << self.w) - 1)
        self.mask = self.ones * self.digit
        self.low = self.pack(f ^ (1 << n)) if f else None
        self.frob = lru_cache(maxsize=20000)(self._frob)
        self.maps = {}

    def pack(self, binary):
        out = 0
        while binary:
            bit = binary & -binary
            out |= 1 << ((bit.bit_length() - 1) * self.w)
            binary ^= bit
        return out

    def add(self, a, b):
        return (a + b) & self.mask

    def neg(self, a):
        return ((self.mask ^ a) + self.ones) & self.mask

    def mul(self, a, b):
        if a < self.mod or b < self.mod:
            return (a * b) & self.mask
        raw = a * b
        if self.prime:
            return ((raw & self.block) + (raw >> self.top)) & self.mask
        lo = raw & self.mask
        hi = (raw >> self.top) & self.mask
        while hi:
            folded = hi * self.low
            lo = self.add(lo, self.neg(folded & self.mask))
            hi = self.neg((folded >> self.top) & self.mask)
        return lo

    def power(self, a, k):
        value = 1
        while k:
            if k & 1:
                value = self.mul(value, a)
            a = self.mul(a, a)
            k >>= 1
        return value

    def _root(self, m):
        residue = 2
        for _ in range(m):
            residue = gf_mul(residue, residue, self.f)
        root = self.pack(residue)
        # Hensel: correct bit j of the root by the binary derivative inverse.
        if self.bits == 1:
            return root
        derivative = 0
        value = 0
        for i in range(self.n, -1, -1):
            derivative = gf_mul(derivative, residue, self.f) ^ value
            value = gf_mul(value, residue, self.f) ^ ((self.f >> i) & 1)
        assert value == 0
        inverse = gf_pow(derivative, (1 << self.n) - 2, self.f)
        for j in range(1, self.bits):
            error = 0
            for i in range(self.n, -1, -1):
                error = self.add(self.mul(error, root), (self.f >> i) & 1)
            error_bit = sum(((error >> (self.w * i + j)) & 1) << i
                            for i in range(self.n))
            delta = gf_mul(error_bit, inverse, self.f)
            root = self.add(root, self.pack(delta) << j)
        return root

    def _frob(self, a, m):
        if a < self.mod or m % self.n == 0:
            return a
        m %= self.n
        if self.prime:
            # Only called on H-invariant elements, on which sigma^n is identity.
            step = pow(2, m, self.prime)
            value = 0
            for i in range(self.length):
                value |= ((a >> (i*self.w)) & self.digit) << (i*step % self.prime*self.w)
            return value
        if m not in self.maps:
            root = self._root(m)
            powers = [1]
            for _ in range(1, self.n):
                powers.append(self.mul(powers[-1], root))
            self.maps[m] = powers
        value = 0
        for b in self.maps[m]:
            value = self.add(value, (a & self.digit) * b)
            a >>= self.w
            if not a:
                break
        return value

    def lift(self, a):
        """a is any binary-section representative, in packed form."""
        if self.bits == 1 or a in (0, 1):
            return a
        for _ in range(2):
            a = self.frob(a, self.n - 1)
            a = self.mul(a, a)
        return a

    def is_zero(self, a):
        if self.prime:
            return a == (a & self.digit) * self.ones
        return a == 0

    def scalar(self, a):
        if self.prime:
            # In the Phi_p factor, 1+X+...+X^(p-1) vanishes.
            c = (a >> (self.w * (self.prime - 1))) & self.digit
            a = self.add(a, self.neg(c * self.ones))
        assert a < self.mod, "terminal failed scalar descent"
        return a


BULK = ((6, 2), (2, 0), (1, 6), (0, 2))
SEAM = BULK + ((3, 1), (1, 0))


@lru_cache(None)
def recipes(seam, signed):
    digits = SEAM if seam else BULK
    out = []
    for multiplicities in product(range(4 if signed else 2), repeat=len(digits)):
        valuation = sum(m >= 2 for m in multiplicities)
        if valuation > int(signed):
            continue
        x, y = (sum(m * v[j] for m, v in zip(multiplicities, digits)) for j in (0, 1))
        out.append((x, y, sum(multiplicities), valuation, multiplicities))
    return out



class Plan:
    """Build the exact support of requested entries before doing ring arithmetic.

    Degree is an exponent on each matrix entry. Store the minimum possible
    exponent in each Boolean segment; request only coefficients contributing
    to the closing degrees. This implements the same relative-degree transfer:
    subtracting the segment length from its degree gives its change in q.
    """

    def __init__(self, n, signed):
        self.n, self.h, self.signed = n, (n-1)//2, signed
        bound = 12 if signed else 6
        carries = [(x, y) for x in range(1, bound+1) for y in range(2, bound+1, 2)]
        self.count = len(carries)
        ix = {z: i for i, z in enumerate(carries)}
        self.letters = [recipes(seam, signed) for seam in (False, True)]
        self.group = {}
        # A finite segment has at most six tokens per bulk slot (and a
        # Kummer-valuation-one alphabet). This sentinel scales with width.
        infinity = 8*(n+1)
        base = [[infinity] * self.count for _ in carries]
        for i, (x, y) in enumerate(carries):
            for r, (a, b, k, v, _) in enumerate(self.letters[0]):
                if (x+a) & 1 or (y+b) & 1:
                    continue
                j = ix.get(((x+a)//2, (y+b)//2))
                if j is not None:
                    self.group.setdefault((i, j, k), []).append((v, r))
                    base[i][j] = min(base[i][j], k)
        self.mins = {1: base}
        self.cut = {}

        def costs(length):
            if length not in self.mins:
                left = length-1 if length & 1 else length//2
                right = length-left
                self.cut[length] = left
                first, second = costs(left), costs(right)
                rows = [[infinity] * self.count for _ in carries]
                for i, row in enumerate(first):
                    total = rows[i]
                    for middle, v in enumerate(row):
                        if v == infinity:
                            continue
                        for j, w in enumerate(second[middle]):
                            if v+w < total[j]:
                                total[j] = v+w
                self.mins[length] = rows
            return self.mins[length]

        length = self.h-1
        minimum = costs(length)
        self.wires = []
        self.schedule = {}
        for t, (target_x, target_y) in enumerate(carries):
            x, y = target_y//2, target_x
            for r, (a, b, k, v, _) in enumerate(self.letters[1]):
                if (x+a) & 1 or (y+b) & 1:
                    continue
                i = ix.get(((x+a)//2, (y+b)//2))
                if i is None:
                    continue
                for slot in range(1+int(signed)):
                    d = self.h+1+slot-k
                    if d < minimum[i][t]:
                        continue
                    key = (length, i, t, d)
                    if self._visit(key):
                        self.wires.append((slot, v, r, key))

        self._prune_registers()

    def _prune_registers(self):
        """Prune structurally zero and unobserved components of A + epsilon B."""
        flags = {}
        for key, terms in self.schedule.items():
            flag = 0
            if key[0] == 1:
                for valuation, _ in terms:
                    flag |= 1 << valuation
            else:
                for left, right in terms:
                    l, r = flags[left], flags[right]
                    if l & r & 1:
                        flag |= 1
                    if (l & 2 and r & 1) or (l & 1 and r & 2):
                        flag |= 2
            flags[key] = flag
        wants = {}
        wires = []
        for slot, valuation, recipe, key in self.wires:
            requested = 3 if slot and not valuation else int(slot or not valuation)
            live = requested & flags[key]
            if live:
                wires.append((slot, valuation, recipe, key))
                wants[key] = wants.get(key, 0) | live
        self.wires = wires
        operations = {}
        for key, terms in reversed(self.schedule.items()):
            need = wants.get(key, 0)
            if not need:
                continue
            if key[0] == 1:
                operations[key] = [(v, r) for v, r in terms if need & (1 << v)]
                continue
            products = []
            for left, right in terms:
                l, r = flags[left], flags[right]
                aa = bool(need & 1 and l & r & 1)
                ba = bool(need & 2 and l & 2 and r & 1)
                ab = bool(need & 2 and l & 1 and r & 2)
                if aa or ba or ab:
                    products.append((left, right, aa, ba, ab))
                    wants[left] = wants.get(left, 0) | int(aa or ab) | (2*ba)
                    wants[right] = wants.get(right, 0) | int(aa or ba) | (2*ab)
            operations[key] = products
        self.schedule = dict(reversed(operations.items()))
        self.used = [{r for key, terms in self.schedule.items() if key[0] == 1
                      for _, r in terms}, {r for _, _, r, _ in self.wires}]

    def _visit(self, key):
        if key in self.schedule:
            return bool(self.schedule[key])
        length, i, j, degree = key
        if length == 1:
            terms = self.group.get((i, j, degree), ())
        else:
            left = self.cut[length]
            right = length-left
            front, back = self.mins[left][i], self.mins[right]
            terms = []
            for mid, a in enumerate(front):
                for first_degree in range(a, degree-back[mid][j]+1):
                    u = (left, i, mid, first_degree)
                    v = (right, mid, j, degree-first_degree)
                    if self._visit(u) and self._visit(v):
                        terms.append((u, v))
        self.schedule[key] = terms
        return bool(terms)

    def walsh(self, ring, a, beta):
        """Exact Walsh integer in signed mode and support bit in binary mode."""
        if ring.is_zero(a):
            if ring.is_zero(beta):
                return (1 << self.n) if self.signed else 1
            return 0
        value = self.evaluate(ring, a, beta)
        return value << (self.h+1) if self.signed else value

    def evaluate(self, ring, a, beta, *, residues=False):
        """Teichmuller inputs; a is nonzero. Return support bit or signed unit."""
        h = self.h
        values = [a, beta, ring.frob(a, h), ring.frob(beta, h),
                  ring.frob(a, 2*h), ring.frob(beta, 2*h)]
        tables = []
        for seam, indices in enumerate(self.used):
            values_here = values if seam else [ring.frob(x, 1) for x in values[:4]]
            # Share products of monomials with a common prefix of labels.
            weights = {(): 1}

            def monomial(labels):
                if labels not in weights:
                    head, tail = labels[:-1], labels[-1]
                    weights[labels] = (values_here[tail] if not head else
                                       ring.mul(monomial(head), values_here[tail]))
                return weights[labels]

            table = {}
            for r in sorted(indices):
                ms = self.letters[seam][r][-1]
                labels = tuple(i for i, m in enumerate(ms) for _ in range(m))
                w = monomial(labels)
                table[r] = ring.mul(3, w) if 3 in ms else w
            tables.append(table)
        add, mul, frob = ring.add, ring.mul, ring.frob
        products = {}
        for key, terms in self.schedule.items():
            length = key[0]
            A = B = 0
            if length == 1:
                for valuation, r in terms:
                    if valuation:
                        B = add(B, tables[0][r])
                    else:
                        A = add(A, tables[0][r])
            else:
                shift = self.cut[length]
                for left, right, aa, ba, ab in terms:
                    a0, a1 = products[left]
                    b0, b1 = products[right]
                    if aa or ba:
                        b0 = frob(b0, shift)
                    if aa:
                        A = add(A, mul(a0, b0))
                    if ba:
                        B = add(B, mul(a1, b0))
                    if ab:
                        B = add(B, mul(a0, frob(b1, shift)))
            products[key] = (A, B)
        q = t = 0
        for slot, valuation, r, key in self.wires:
            A, B = products[key]
            weight = tables[1][r]
            if not slot:
                if not valuation:
                    q = add(q, mul(weight, A))
            else:
                term = A if valuation else add(add(A, A), B)
                t = add(t, mul(weight, term))
        M = (1 << self.n)-1
        Q = ring.scalar(mul(M % ring.mod, q))
        if not self.signed:
            return Q
        T = ring.scalar(mul(M % ring.mod, t))
        D = h+1
        assert (T-D*Q) % 2 == 0
        signed = ((-1)**D * ((D+1)*Q-T)) % 4
        assert signed in (0, 1, 3)
        unit = -1 if signed == 3 else signed
        return (unit, Q, T) if residues else unit


def trace_mask(f):
    """Newton power sums Tr(1), ..., Tr(X^(n-1))."""
    n = f.bit_length()-1
    traces = [n & 1]
    for k in range(1, n):
        tr = (k & 1) & (f >> (n-k))
        for j in range(1, k):
            tr ^= ((f >> (n-j)) & 1) * traces[k-j]
        traces.append(tr & 1)
    return sum(b << j for j, b in enumerate(traces))


def power_basis_dual_map(f):
    """Return the map from physical bit labels to trace-dual field elements."""
    n = f.bit_length()-1
    derivative = sum(((f >> i) & 1) << (i-1) for i in range(1, n+1, 2))
    inverse = gf_pow(derivative, (1 << n)-2, f)

    def convert(y):
        reverse_y = sum(((y >> i) & 1) << (n-1-i) for i in range(n))
        product_over_f2 = 0
        for i in range(n):
            if reverse_y & (1 << i):
                product_over_f2 ^= f << i
        return gf_mul(product_over_f2 >> n, inverse, f)

    return convert


def check_trace_dual(f):
    n = f.bit_length()-1
    trace = trace_mask(f)
    convert = power_basis_dual_map(f)
    for y in (0, 1, 1 << (n-1), (1 << n)-1, (1 << n)//3):
        beta = convert(y)
        physical = sum(((gf_mul(beta, 1 << i, f) & trace).bit_count() & 1) << i
                       for i in range(n))
        assert physical == y


def born_sample(plan, ring, a, encode_label, draw_bits=randbits):
    """Exact physical label. The encoder returns a packed binary field element."""
    if plan.signed or ring.bits != 1:
        raise ValueError("Born sampling requires the binary support transfer")
    if ring.is_zero(a):
        return 0
    while True:
        y = draw_bits(plan.n)
        if plan.walsh(ring, a, encode_label(y)):
            return y


def primitive(f):
    order = (1 << (f.bit_length()-1))-1
    for g in range(2, order+1):
        if all(gf_pow(g, order//p, f) != 1 for p in factors(order)):
            return g
    raise ValueError("no generator")


def trace_cycle(f, g):
    """Tr(g^i) for 0 <= i < 2^n-1, generated by polynomial field arithmetic."""
    n = f.bit_length()-1
    order = (1 << n)-1
    cycle = bytearray(order)
    tm = trace_mask(f)
    v = 1
    if g == 2:
        for i in range(order):
            cycle[i] = (v & tm).bit_count() & 1
            v <<= 1
            if v >> n:
                v ^= f
    else:
        lookup = [[gf_mul(g, b << s, f) for b in range(256)]
                  for s in range(0, n, 8)]
        for i in range(order):
            cycle[i] = (v & tm).bit_count() & 1
            w = 0
            for table in lookup:
                w ^= table[v & 255]
                v >>= 8
            v = w
    assert v == 1
    return cycle


def direct_oracle(cycle, d):
    """Bit-parallel Hamming count of all 2^n direct character terms.

    Each integer byte is 0 or 1. Rotations merely reindex x=g^j.
    """
    M = len(cycle)
    linear = int.from_bytes(cycle, "little")
    nonlinear = int.from_bytes(bytes(cycle[(j*d) % M] for j in range(M)), "little")
    inv_d = pow(d, -1, M)

    def rotate(word, shift):
        shift = (shift % M)*8
        return (word >> shift) | ((word & ((1 << shift)-1)) << (8*M-shift))

    def evaluate(a_log, beta_log):
        a = 0 if a_log is None else rotate(nonlinear, a_log*inv_d)
        b = 0 if beta_log is None else rotate(linear, beta_log)
        return M + 1 - 2*(a^b).bit_count()
    return evaluate


def period_data(n):
    for t in range(2, 1000, 2):
        p = t*n+1
        if any(p % q == 0 for q in range(2, isqrt(p)+1)):
            continue
        if any(pow(2, (p-1)//q, p) == 1 for q in factors(n)
               if (p-1) % q == 0):
            # gcd(n,(p-1)/ord_p(2)) must be one.
            continue
        generator = next(g for g in range(2, p)
                         if all(pow(g, (p-1)//q, p) != 1 for q in factors(p-1)))
        H = [pow(generator, n*i, p) for i in range(t)]
        assert len({u*pow(2, j, p) % p for u in H for j in range(n)}) == p-1
        return p, sum(1 << u for u in H)
    raise ValueError("no small type found")


def period_modulus(n, p, eta_bits):
    binary = Ring(n, 1, prime=p)
    eta = binary.pack(eta_bits)
    poly = [1]
    for i in range(n):
        conjugate = binary.frob(eta, i)
        result = [0] * (len(poly)+1)
        for j, coeff in enumerate(poly):
            result[j] ^= binary.mul(conjugate, coeff)
            result[j+1] ^= coeff
        poly = result
    f = sum(binary.scalar(c) << i for i, c in enumerate(poly))
    assert f.bit_length() == n+1
    return f


def embed(ring, word, eta_bits):
    """Map binary polynomial coordinates into the selected test ring's residue field."""
    if not ring.prime:
        return ring.pack(word)
    # Use canonical binary coefficients to choose a section before lifting.
    mask = ring.ones
    eta = ring.pack(eta_bits)
    a = 0
    for i in reversed(range(word.bit_length())):
        a = (ring.mul(a, eta) & mask) ^ ((word >> i) & 1)
    return a


def subfield_oracle(n, beta):
    """Coefficients 1,beta in GF(2^k), using the modulus chosen by modulus(k)."""
    prime = max(factors(n))
    k = n//prime
    if k == 1:
        small_sum = 1 + (-1)**(1 ^ beta)
    else:
        f = modulus(k)
        M = (1 << k)-1
        e = (pow(2, (n-1)//2, M)+3) % M
        trace = trace_mask(f)
        small_sum = 1
        for x in range(1, M+1):
            phase = gf_pow(x, e, f) ^ gf_mul(x, beta, f)
            small_sum += (-1)**((phase & trace).bit_count() & 1)
    scale = 1 << ((n+1)//2)
    return next(s for s in (0, 1, -1) if (s*scale-small_sum) % prime == 0)


def raw_divided(ring, a, beta):
    """Literal normalized torus moments from unordered label multisets (small n)."""
    from itertools import combinations_with_replacement
    n = ring.n
    d = (1 << ((n-1)//2))+3
    M = (1 << n)-1
    labels = [((v << i) % M, ring.frob(c, i)) for v, c in ((d,a),(1,beta))
              for i in range(n)]
    totals = []
    for extra in (0, 1):
        result = 0
        for seq in combinations_with_replacement(range(2*n), (n+1)//2+extra):
            if sum(labels[i][0] for i in seq) % M:
                continue
            mults = [seq.count(i) for i in set(seq)]
            repeats = sum(m >= 2 for m in mults)
            assert max(mults) <= 3 and repeats <= extra
            coeff = ((1 << (extra-repeats)) * (3 if 3 in mults else 1)) % 8
            for i in seq:
                coeff = ring.mul(coeff, labels[i][1])
            result = ring.add(result, coeff)
        totals.append(ring.scalar(ring.mul(M % 8, result)))
    return tuple(totals)


def run_small(n, cyclo=False):
    p, eta_bits = period_data(n) if cyclo else (None, None)
    f = period_modulus(n, p, eta_bits) if cyclo else modulus(n)
    check_trace_dual(f)
    g = primitive(f)
    cycle = trace_cycle(f, g)
    M = len(cycle)
    h = (n-1)//2
    d = (1 << h)+3
    support, signed = Plan(n, False), Plan(n, True)
    rings = [Ring(n, bits, prime=p, f=None if p else f) for bits in (1, 3)]
    direct = direct_oracle(cycle, d)
    for plan, ring in zip((support, signed), rings):
        for b_log in (None, 0, 1):
            beta = 0 if b_log is None else gf_pow(g, b_log, f)
            wanted = direct(None, b_log)
            actual = plan.walsh(ring, 0, ring.lift(embed(ring, beta, eta_bits)))
            assert actual == (wanted if plan.signed else int(wanted != 0))
    if n == 5:
        pairs = [(0,b) for b in [None, *range(M)]]
    else:
        pairs = [(0,None)]
        found = {0}
        for b in range(M):
            sign = direct(0,b) // (1 << (h+1))
            if sign not in found:
                found.add(sign)
                pairs.append((0,b))
            if len(found) == 3:
                break
    # Change variables x -> g^2 x in the direct sum.
    a,b = next((a,b) for a,b in pairs if b is not None)
    covariant = ((a+2*d) % M, (b+2) % M)
    pairs.append(covariant)
    signs, seen = set(), {}
    for a_log,b_log in pairs:
        want = direct(a_log, b_log)
        a = gf_pow(g, a_log, f)
        b = 0 if b_log is None else gf_pow(g, b_log, f)
        out = []
        for plan, R in zip((support, signed), rings):
            aa, bb = [R.lift(embed(R, v, eta_bits)) for v in (a,b)]
            if n == 5 and plan.signed and b_log in (None, 1, 4):
                unit, Q, T = plan.evaluate(R, aa, bb, residues=True)
                assert (Q, T) == raw_divided(R, aa, bb)
            else:
                unit = plan.evaluate(R, aa, bb)
            out.append(unit)
        assert out[0] == abs(out[1]) and (out[1] << (h+1)) == want
        seen[a_log,b_log] = want
        signs.add(out[1])
    assert seen[covariant] == seen[next((a,b) for a,b in pairs if b is not None)]
    assert signs == {-1, 0, 1}
    if n == 5:
        field = rings[0]
        physical_basis = ([gf_pow(2, 1 << i, f) for i in range(n)] if cyclo
                          else [1 << i for i in range(n)])
        trace = trace_mask(f)
        by_label = {}
        supported = []
        for b_log in [None, *range(M)]:
            b = 0 if b_log is None else gf_pow(g, b_log, f)
            y = sum(((gf_mul(b, z, f) & trace).bit_count() & 1) << i
                    for i, z in enumerate(physical_basis))
            by_label[y] = embed(field, b, eta_bits)
            if seen[0, b_log]:
                supported.append(y)
        assert len(by_label) == 1 << n and len(supported) == 1 << (n-1)
        if cyclo:
            # The native period basis is self-dual.
            periods = [field.frob(field.pack(eta_bits), i) for i in range(n)]
            def encode(y):
                value = 0
                for i, period in enumerate(periods):
                    if y & (1 << i):
                        value = field.add(value, period)
                return value
        else:
            convert = power_basis_dual_map(f)
            def encode(y):
                return field.pack(convert(y))
        assert all(field.is_zero(field.add(encode(y), b)) for y, b in by_label.items())
        assert {y for y in by_label if support.walsh(field, 1, encode(y))} == set(supported)
        draws = iter((0, supported[0]))  # zero is rejected for this permutation
        assert born_sample(support, field, 1, encode, lambda _: next(draws)) == supported[0]
        assert born_sample(support, field, 0, encode, lambda _: next(draws)) == 0
    R = rings[-1]
    sample = R.lift(embed(R, g, eta_bits))
    assert R.frob(sample, 1) == R.mul(sample, sample)
    assert R.frob(R.frob(sample, n-1), 1) == sample
    if cyclo:
        # Identical residue inputs represented in two unramified ring models.
        poly = Ring(n, 3, f=f)
        cyc = rings[-1]
        a, b = g, gf_pow(g, 2, f)
        ab_poly = [poly.lift(poly.pack(z)) for z in (a,b)]
        ab_cyc = [cyc.lift(embed(cyc, z, eta_bits)) for z in (a,b)]
        assert signed.evaluate(poly, *ab_poly, residues=True) == signed.evaluate(
            cyc, *ab_cyc, residues=True)
    return len(pairs) + 3  # three linear-phase cases above


def run_orbit(n, cyclo, generic=False):
    prime, eta = period_data(n) if cyclo else (None,None)
    f = None if cyclo else modulus(n)
    plans = [Plan(n, False), Plan(n, True)]
    for plan in plans:
        R = Ring(n, 3 if plan.signed else 1, prime=prime, f=f)
        for bit in (0, 1):
            want = subfield_oracle(n, bit)
            if not plan.signed:
                want = abs(want)
            assert plan.evaluate(R, 1, bit) == want
        if n == 123 and not cyclo:
            # Find the binary generator of F8 inside this quotient. Its inverse
            # belongs to the other cubic orbit, so one of the two solves X^3+X+1.
            for candidate in range(2, 16):
                z = R.power(R.lift(R.pack(candidate)), ((1 << n)-1)//7)
                if z != 1:
                    break
            assert z != 1 and R.power(z, 7) == 1
            def root_error(w):
                return R.add(R.add(R.power(w, 3), w), 1) & R.ones
            if root_error(z):
                z = R.power(z, 6)
            assert root_error(z) == 0 and modulus(3) == 0b1011
            for exponent in (1, 3):
                beta = gf_pow(2, exponent, modulus(3))
                expected = subfield_oracle(n, beta)
                assert plan.evaluate(R, 1, R.power(z, exponent)) == (
                    expected if plan.signed else abs(expected))
        if generic:
            # The change of variable x -> c*x produces non-prime-field inputs.
            c = R.lift(R.pack(eta) if cyclo else R.pack(2))
            d_power = R.mul(R.frob(c, (n-1)//2), R.power(c, 3))
            assert R.frob(c, 1) != c
            assert plan.evaluate(R, d_power, c) == want


def count_schedule(n, signed):
    """Counts the actual contraction's mul calls (including scalar products).

    Excludes the separate ring Frobenius, input lift and other setup. Products
    whose inputs happen to specialize to 0 or 1 still count.
    """
    plan = Plan(n, signed)
    bulk = sum(aa+ba+ab for key, terms in plan.schedule.items() if key[0] > 1
               for _, _, aa, ba, ab in terms)
    local = scalar = 0
    for seam, indices in enumerate(plan.used):
        prefixes = set()
        for r in indices:
            ms = plan.letters[seam][r][-1]
            labels = tuple(i for i, m in enumerate(ms) for _ in range(m))
            prefixes.update(labels[:end] for end in range(2, len(labels)+1))
            scalar += 3 in ms
        local += len(prefixes)
    seam_count = len(plan.wires)
    torus = 1+int(signed)
    return bulk, local, scalar, seam_count, torus, bulk+local+scalar+seam_count+torus


def rank_graph(signed):
    """Trim the relative-degree carry relation for all possible lengths."""
    from collections import defaultdict

    s = 1 + int(signed)
    states = set(product(range(1, 6*s+1), range(2, 6*s+1, 2),
                         range(-s, 2+2*s), range(s)))

    def arcs(state, seam):
        x, y, q, v = state
        for a, b, k, dv, ms in recipes(seam, signed):
            if (x+a) % 2 or (y+b) % 2:
                continue
            dest = ((x+a)//2, (y+b)//2, q+k-1, v+dv)
            if dest in states:
                yield dest, ms

    def closure(initial, relation):
        live = set(initial)
        stack = list(live)
        while stack:
            for dest in relation[stack.pop()]:
                if dest not in live:
                    live.add(dest)
                    stack.append(dest)
        return live

    edges = {src: list(arcs(src, False)) for src in states}
    forwards = {src: {dest for dest, _ in row} for src, row in edges.items()}
    backwards = defaultdict(set)
    for src, dests in forwards.items():
        for dest in dests:
            backwards[dest].add(src)
    for x, y in product(range(1, 3*s+1), range(1, 6*s+1)):
        seeds = list(arcs((x, y, 0, 0), True))
        ends = {(y, 2*x, q, v) for q in range(1, s+1) for v in range(q)}
        live = closure((i for i, _ in seeds), forwards) & closure(ends, backwards)
        arcs_here = {(i, j, m) for i in live for j, m in edges[i] if j in live}
        if arcs_here:
            yield (live, arcs_here, {((x, y), i, m) for i, m in seeds if i in live},
                   {((x, y), i) for i in ends & live})


def rank_hankel(graph, signed, positive=False, precision=None, gauge=None):
    """Minimum free dimension from residual modules over F2 or Z/8."""
    from collections import defaultdict
    states, edges, seeds, ends = graph
    width = len(states)
    ix = {s: k for k, s in enumerate(sorted(states))}
    bits = precision or (3 if signed else 1)
    # One Python integer per vector; 4-bit lanes leave a guard bit for addition.
    ones = ((1 << (4*width)) - 1) // 15
    mod_mask = ((1 << bits)-1)*ones

    def close(generators, maps, dimension, suppress_empty=False):
        mask = ((1 << bits)-1) * (((1 << (4*dimension))-1)//15)
        rebits = mask // ((1 << bits)-1)  # every lane's least significant bit
        rows = {}
        todo = []

        def insert(vec):
            while vec:
                for j in range(bits):
                    layer = vec & (rebits << j)
                    if layer:
                        break
                pivot = (j, (layer & -layer).bit_length()-1)
                if pivot in rows:
                    vec = (vec+rows[pivot]) & mask
                else:
                    # Add the additive inverse without borrowing across lanes.
                    rows[pivot] = ((mask ^ vec)+rebits) & mask
                    todo.append(vec)
                    vec = (2*vec) & mask
        for vec in generators:
            if suppress_empty:
                todo.append(vec)
            else:
                insert(vec)
        while todo:
            vec = todo.pop()
            for arcs in maps:
                dest = 0
                for i, j, weight in arcs:
                    coefficient = (vec >> (4*i)) & ((1 << bits)-1)
                    dest = (dest + (((coefficient*weight) % (1 << bits)) << (4*j))) & mask
                insert(dest)
        return list(rows.values())

    right = defaultdict(list)
    left = defaultdict(list)
    for src, dst, ms in edges:
        sym = ms[::2]  # beta = 1, the nonlinear pair stays symbolic
        weight = 3 if 3 in ms else 1
        right[sym].append((ix[src], ix[dst], weight))
        left[sym].append((ix[dst], ix[src], weight))
    start = defaultdict(int)
    for a, i, ms in seeds:
        key = a, ms[::2]
        start[key] = (start[key] + ((3 if 3 in ms else 1) << (4*ix[i]))) & mod_mask
    end = defaultdict(int)
    for a, i in ends:
        q, v = i[2:]
        if gauge:
            q -= gauge[a]
        key = a, q
        weight = 2 if q == 2 and v == 0 else 1  # t = 2*A_binary + A_repeat
        end[key] = (end[key] + (weight << (4*ix[i]))) & mod_mask
    reachable = close(start.values(), right.values(), width, positive)
    observable = close(end.values(), left.values(), width)
    # In a dot product only digit planes whose powers add to < bits survive.
    def planes(v):
        return tuple((v >> j) & ones for j in range(bits))
    columns = list(map(planes, observable))
    images = []
    for r in map(planes, reachable):
        row = 0
        for k, o in enumerate(columns):
            dot = sum((r[i] & o[j]).bit_count() << (i+j)
                      for i in range(bits) for j in range(bits-i))
            row |= (dot % (1 << bits)) << (4*k)
        images.append(row)
    dim = len(columns)
    image_mask = ((1 << bits)-1) * (((1 << (4*dim))-1)//15)
    log_h = len(close(images, (), dim))
    log_twice_h = len(close(((2*v) & image_mask for v in images), (), dim))
    return log_h, log_twice_h, log_h-log_twice_h


def rank_shifted(graphs, extra):
    """Shift relative degree independently per start. Matching readout unwinds it."""
    states, arcs, seeds, ends = (set() for _ in range(4))
    gauge = {}
    for live, edges, initial, final in graphs:
        start = next(iter(initial))[0]
        k = -min(i[2] for i in live) + (start in extra)
        gauge[start] = k

        def shift(i):
            return i[0], i[1], i[2]+k, i[3]

        states.update(map(shift, live))
        arcs.update((shift(i), shift(j), m) for i, j, m in edges)
        seeds.update((a, shift(i), m) for a, i, m in initial)
        ends.update((a, shift(i)) for a, i in final)
    return (states, arcs, seeds, ends), gauge


def scc_sizes(graph):
    """Strong components by intersecting forward and reverse reachability."""
    states, edges, _, _ = graph
    forward = {i: set() for i in states}
    reverse = {i: set() for i in states}
    for i, j, _ in edges:
        forward[i].add(j)
        reverse[j].add(i)

    def reachable(start, relation):
        seen, work = {start}, [start]
        while work:
            for nxt in relation[work.pop()] - seen:
                seen.add(nxt)
                work.append(nxt)
        return seen

    remaining = set(states)
    sizes = []
    while remaining:
        first = next(iter(remaining))
        component = reachable(first, forward) & reachable(first, reverse)
        sizes.append(len(component))
        remaining -= component
    return sorted(sizes)


def periodic_images(initial, edges):
    """Exact-length Boolean images until the first repeated set."""
    image = frozenset(initial)
    first = {}
    images = []
    while image not in first:
        first[image] = len(images)
        images.append(image)
        image = frozenset(j for i in image for j in edges[i])
    transient = first[image]
    period = len(images) - transient

    def at(k):
        return images[k if k < transient else transient + (k - transient) % period]

    return at, transient, period


def path_images(graph):
    states, edges, seeds, ends = graph
    forward = {i: set() for i in states}
    reverse = {i: set() for i in states}
    for i, j, _ in edges:
        forward[i].add(j)
        reverse[j].add(i)
    prefix = periodic_images((i for _, i, _ in seeds), forward)
    suffix = periodic_images((i for _, i in ends), reverse)
    return forward, prefix, suffix


def sequential_bulk_count(n, signed):
    """One product per grouped nonempty live edge, excluding the seam."""
    slots = (n - 3) // 2
    total = 0
    for graph in rank_graph(signed):
        edges, (prefix, f0, fp), (suffix, b0, bp) = path_images(graph)

        def at(offset):
            target = suffix(slots - 1 - offset)
            return sum(len(edges[i] & target) for i in prefix(offset))

        first = min(f0, slots)
        last = max(first, slots - b0)
        total += sum(at(k) for k in range(first))
        total += sum(at(k) for k in range(last, slots))
        period = lcm(fp, bp)
        for k in range(first, min(first + period, last)):
            total += at(k) * (1 + (last - 1 - k) // period)
    return total


def verify_ranks():
    from collections import Counter
    for signed in (False, True):
        graphs = list(rank_graph(signed))
        shared = tuple(set.union(*parts) for parts in zip(*graphs))
        shape = (len(shared[0]), len({i[:2] for i in shared[0]}),
                 sum(i[3] == 0 for i in shared[0]), len(shared[1]))
        assert shape == ((210, 39, 95, 625) if signed else (53, 18, 53, 106))
        assert scc_sizes(shared) == ([1]*82 + [8]*16 if signed else [1]*5 + [8]*6)
        if signed:
            for h, expected in ((40, (203, 207, 208)), (41, (202, 206, 207))):
                layers = [set() for _ in range(h)]
                for graph in graphs:
                    _, (prefix, _, _), (suffix, _, _) = path_images(graph)
                    for k, layer in enumerate(layers):
                        layer.update(prefix(k) & suffix(h - 1 - k))
                assert (len(layers[20]), len(set.union(*layers[:-1])),
                        len(set.union(*layers))) == expected
        ranks = Counter(rank_hankel(g, signed)[2] for g in graphs)
        answer = rank_hankel(shared, signed)
        expected = {9: 2, 11: 2, 18: 16, 19: 1, 38: 1, 39: 1, 52: 16} if signed else {10: 2, 17: 16}
        assert ranks == expected
        assert answer == ((563, 375, 188) if signed else (53, 0, 53))
        if signed:
            assert rank_hankel(shared, True, precision=2) == (375, 187, 188)
            assert Counter(rank_hankel(g, True, precision=2)[2] for g in graphs) == expected
        extra = {(1, 1), (1, 3), (1, 6), (2, 1), (2, 2), (2, 5), (2, 6),
                 (2, 11), (2, 12), (3, 1), (3, 4), (3, 6), (3, 7), (3, 11),
                 (4, 2), (4, 4), (4, 10), (4, 12), (5, 2), (5, 6), (6, 2)}
        gauges = [(set(), (27, 27, 0, 27))]
        if signed:
            gauges = [(set(), (107, 260, 173, 87)), (extra, (105, 255, 170, 85))]
        for offsets, reference in gauges:
            graph, gauge = rank_shifted(graphs, offsets)
            shifted = (len(graph[0]), *rank_hankel(graph, signed, gauge=gauge))
            assert shifted == reference
            blocks = [1]*3 + [8]*3
            if signed:
                blocks = [1]*(41 if offsets else 43) + [8]*8
            assert scc_sizes(graph) == blocks
            print("shared shifted states/Hankel logs/rank", shifted)
        # Lower bound uses only strictly positive bulk lengths.
        witness = max(graphs, key=lambda g: len(g[0]))
        assert rank_hankel(witness, signed, positive=True)[2] == max(ranks)
        print("signed" if signed else "support", "individual ranks/counts", dict(sorted(ranks.items())),
              "shared Hankel logs/rank", answer)


def main():
    if not __debug__:
        raise SystemExit("Run without -O: this verifier uses executable assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extended", action="store_true",
                        help="cross-check all requested widths in both bases and test "
                             "full-degree covariance at every listed large width")
    parser.add_argument("--counts", action="store_true",
                        help="print exact contraction multiplication counts and exit")
    parser.add_argument("--widths", nargs="+", type=int, default=[10001, 100001, 1000001],
                        help="odd Welch widths for --counts")
    parser.add_argument("--ranks", action="store_true",
                        help="certify formal Welch Hankel ranks and exit")
    args = parser.parse_args()
    if args.ranks:
        verify_ranks()
        return
    if args.counts:
        print("n mode bulk local_products odd_units seam torus total sequential_bulk")
        for n in args.widths:
            if n < 5 or n % 2 == 0:
                parser.error("Welch widths must be odd and at least 5")
            for signed in (False, True):
                print(n, "signed" if signed else "support", *count_schedule(n, signed),
                      sequential_bulk_count(n, signed))
        return
    small = tuple(range(5, 22, 2))
    cyc_small = small if args.extended else (5, 9, 11)
    poly_large = (31, 61, 123, 251)
    cyc_large = (23, 29, 35, 53, 89, 113, 251)
    if args.extended:
        cyc_large = tuple(sorted(set(cyc_large) | set(poly_large)))
    poly_n = sum(run_small(n) for n in small)
    print(f"Direct polynomial-basis Walsh sums passed: {poly_n} inputs, widths {small}.")
    cyc_n = sum(run_small(n, True) for n in cyc_small)
    print(f"Direct cyclotomic Walsh sums passed: {cyc_n} inputs, widths {cyc_small}.")
    for n in poly_large:
        run_orbit(n, False, args.extended or n <= 61)
    print(f"Subfield-orbit polynomial checks passed at {poly_large}, including F8 at 123.")
    for n in cyc_large:
        run_orbit(n, True, args.extended or n <= 35)
    print(f"Subfield-orbit cyclotomic checks passed at {cyc_large}.")
    print(f"Direct multiset q,t mod 8 passed at 5; cross-basis q,t passed at {cyc_small}.")
    print("Exact Born acceptance sets and rejection sampling passed in both bases at 5.")


if __name__ == "__main__":
    main()
