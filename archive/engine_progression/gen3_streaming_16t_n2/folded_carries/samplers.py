"""Exact Fourier amplitudes and fair-bit Born samplers for the Track 3 families.

Physical inputs/outputs are little-endian bit masks. Amplitudes use the normalized
H-phase-H convention. The only external code is the repository's Goal 44 arithmetic.
"""
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from math import comb, factorial, isqrt
from secrets import randbits

from .elliptic import elliptic_trace
from .field_fourier import FieldFourier
from .finite_field import BinaryField, ExtensionField, TraceDualColumns, inverse, matvec, transpose


def parity(x):
    return x.bit_count() & 1


def bits(word):
    while word:
        bit = word & -word
        yield bit.bit_length() - 1
        word ^= bit


def check_word(word, width):
    if not isinstance(word, int) or not 0 <= word < 1 << width:
        raise ValueError("bit mask outside the register")


class Span:
    """Binary elimination with preimages in the original column numbering."""

    def __init__(self, columns=()):
        self.pivots = {}
        self.basis = []
        self.kernel = []
        for j, col in enumerate(columns):
            value, preimage = self.reduce(col, 1 << j)
            if value:
                self.pivots[value.bit_length()-1] = value, preimage
                self.basis.append(col)
            else:
                self.kernel.append(preimage)

    def reduce(self, x, preimage=0):
        while x and (row := self.pivots.get(x.bit_length()-1)):
            x ^= row[0]
            preimage ^= row[1]
        return x, preimage

    def solve(self, x):
        residue, word = self.reduce(x)
        if residue:
            raise ValueError("outside the span")
        return word


@dataclass(frozen=True)
class Cyclo:
    """Q[z]/(z^4+1), z=exp(pi i/4). Exact reals embed in the same basis."""
    c: tuple

    def __add__(self, other):
        return Cyclo(tuple(a+b for a, b in zip(self.c, other.c)))

    def __sub__(self, other):
        return self + other.scale(-1)

    def scale(self, k):
        return Cyclo(tuple(a*k for a in self.c))

    def __mul__(self, other):
        v = [0]*4
        for i, a in enumerate(self.c):
            for j, b in enumerate(other.c):
                v[(i+j) % 4] += (-1 if i+j >= 4 else 1)*a*b
        return Cyclo(tuple(v))

    def norm2(self):
        a,b,c,d = self.c
        return self * Cyclo((a,-d,-c,-b))

    def sign(self):
        a,b,c,d = self.c
        if c or b != -d:
            raise ValueError("ordered comparison needs a real value")
        if a*b >= 0:
            return (a+b > 0) - (a+b < 0)
        delta = a*a-2*b*b
        return ((delta > 0)-(delta < 0)) * (1 if a > 0 else -1)


ZERO = Cyclo((0,0,0,0))
ONE = Cyclo((1,0,0,0))
ROOT = tuple(Cyclo(tuple((1 if j < 4 else -1) if k == j % 4 else 0
                         for k in range(4))) for j in range(8))


def coin(mass, total, getbits):
    """Exact Bernoulli(mass/total) using real algebraic comparisons."""
    if total.sign() <= 0 or mass.sign() < 0 or (total-mass).sign() < 0:
        raise ArithmeticError("invalid probability")
    if mass in (ZERO, total):
        return mass == total
    prefix, den = 0, 1
    while True:
        prefix = 2*prefix + getbits(1)
        den *= 2
        threshold = mass.scale(den)
        if (threshold-total.scale(prefix+1)).sign() >= 0:
            return True
        if (threshold-total.scale(prefix)).sign() <= 0:
            return False


def local_amp(power, bit):
    return (ONE + ROOT[(power+4*bit) % 8]).scale(Fraction(1,2))


class DualCode:
    """MacWilliams Fourier transform of raw (parity mask, Z/8 coefficient) rows.

    The independent-variable count is width. The admitted dual dimension is
    at most ceil(log2(t+1)); dependent checks are read directly from the rows.
    """
    def __init__(self, width, gates):
        self.width = width
        reduced = defaultdict(int)
        for mask, coefficient in gates:
            check_word(mask, width)
            if mask:
                reduced[mask] += coefficient
        rows = [(m,k % 8) for m,k in reduced.items() if k % 8]
        self.masks = [m for m,_ in rows]
        self.local = [tuple(local_amp(k,b) for b in (0,1)) for _,k in rows]
        self.span = Span(self.masks)
        if len(self.span.kernel) > len(rows).bit_length():
            raise ValueError("dual dimension exceeds the polynomial family")
        self.dual = [0]
        for relation in self.span.kernel:
            self.dual += [s ^ relation for s in self.dual]

    def terms(self, word):
        check_word(word, self.width)
        residue, rep = self.span.reduce(word)
        if not residue:
            for d in self.dual:
                v = rep ^ d
                product = ONE
                for j, row in enumerate(self.local):
                    product = product * row[v >> j & 1]
                yield product

    def amplitude(self, word):
        return sum(self.terms(word), ZERO)

    def probability(self, word):
        return self.amplitude(word).norm2()

    def sample(self, getbits=randbits):
        while True:
            word = 0
            for mask, row in zip(self.masks, self.local):
                if coin(row[1].norm2(), ONE, getbits):
                    word ^= mask
            terms = list(self.terms(word))
            envelope = sum((a.norm2() for a in terms), ZERO).scale(len(terms))
            if coin(sum(terms, ZERO).norm2(), envelope, getbits):
                return word


class SquareCode:
    """The square boss Z(A,y) when rank(A-I) <= ceil(log2(n+1))."""
    def __init__(self, rows):
        self.n = len(rows)
        for row in rows:
            check_word(row, self.n)
        differences = [r ^ (1 << i) for i,r in enumerate(rows)]
        self.basis = Span(differences).basis
        h = len(self.basis)
        if h > self.n.bit_length():
            raise ValueError("rank of A-I exceeds the polynomial family")
        span = Span(self.basis)
        coords = [span.solve(d) for d in differences]
        self.strata = []
        for s in range(1 << h):
            flips = sum(parity(s & d) << i for i,d in enumerate(coords))
            self.strata.append((flips, ROOT[flips.bit_count() % 8]))
        self.shifts = [matvec(self.basis,t) for t in range(1 << h)]

    def terms(self, y):
        check_word(y, self.n)
        for s,(flips,phase) in enumerate(self.strata):
            m = self.n-flips.bit_count()
            for t,shift in enumerate(self.shifts):
                frequency = y ^ shift
                if frequency & flips:
                    yield ZERO
                else:
                    # (1+i)/2 = zeta/sqrt(2), (1-i)/2 = zeta^-1/sqrt(2).
                    k = m-2*frequency.bit_count()+4*parity(s & t)
                    value = phase * ROOT[k % 8]
                    if m & 1:
                        value = value * (ROOT[1]-ROOT[3])
                    yield value.scale(Fraction(1,1 << ((m+1)//2)))

    def amplitude(self, word):
        return sum(self.terms(word), ZERO).scale(Fraction(1,len(self.shifts)))

    def probability(self, word):
        return self.amplitude(word).norm2()

    def sample(self, getbits=randbits):
        h = len(self.basis)
        while True:
            flips,_ = self.strata[getbits(h)]
            word = (getbits(self.n) & ~flips) ^ self.shifts[getbits(h)]
            terms = list(self.terms(word))
            envelope = sum((a.norm2() for a in terms), ZERO).scale(len(terms))
            if coin(sum(terms,ZERO).norm2(), envelope, getbits):
                return word


class LiftRing:
    """(Z/2^p)[X]/(P), P the monic 0/1 lift of the binary field modulus.

    Kronecker packing gives carry-free ordinary polynomial convolution.
    """
    def __init__(self, field, precision):
        self.n = field.degree
        self.p = precision
        self.mask = (1 << precision)-1
        self.stride = 2*precision+self.n.bit_length()+1
        self.lower = list(bits(field.modulus ^ (1 << self.n)))
        self.slotmask = (1 << self.stride)-1

    def pack(self, v):
        return sum((x & self.mask) << (self.stride*i) for i,x in enumerate(v))

    def unpack(self, x):
        return [(x >> (self.stride*i)) & self.mask for i in range(self.n)]

    def add(self, a, b):
        if a <= self.mask and b <= self.mask:
            return (a+b) & self.mask
        return self.pack(self.unpack(a+b))

    def scale(self, a, b):
        if a <= self.mask:
            return (a*b) & self.mask
        return self.pack([x*b for x in self.unpack(a)])

    def mul(self, a, b):
        if a <= self.mask and b <= self.mask:
            return (a*b) & self.mask
        if not a or not b:
            return 0
        v = a*b
        coeff = [(v >> (i*self.stride)) & self.mask for i in range(2*self.n-1)]
        for i in range(2*self.n-2, self.n-1,-1):
            for j in self.lower:
                coeff[i-self.n+j] -= coeff[i]
        return self.pack(coeff[:self.n])

    def teich(self, a):
        result = self.pack([(a >> j) & 1 for j in range(self.n)])
        if a > 1:
            for _ in range(((self.p+self.n-1)//self.n)*self.n):
                result = self.mul(result,result)
        return result

    def trace(self, a):
        return sum((self.mul(a, 1 << (self.stride*i)) >> (self.stride*i)) & self.mask
                   for i in range(self.n)) & self.mask


class RingQuadratic:
    """Trace_8(b X^2 + 2a X), X=U+2V in polynomial-basis binary digits.

    a and b use ordinary 0/1 polynomial representatives; b has nonzero residue.
    Optional basis columns recode both digit vectors in the residue field.
    """
    def __init__(self, modulus, a, b, basis=None):
        field = BinaryField(modulus)
        self.n = n = field.degree
        check_word(a,n)
        check_word(b,n)
        if not b:
            raise ValueError("the quadratic coefficient must be a unit")
        basis = [1 << i for i in range(n)] if basis is None else list(basis)
        if len(basis) != n or len(Span(basis).basis) != n:
            raise ValueError("expected a binary basis")
        for e in basis:
            check_word(e,n)
        ring = LiftRing(field,3)
        def lift(x):
            return ring.pack([(x >> i) & 1 for i in range(n)])
        ar, br = lift(a), lift(b)
        e = list(map(lift,basis))
        self.gram = [[ring.trace(ring.mul(br,ring.mul(u,v))) for v in e] for u in e]
        self.diag = [(self.gram[i][i]+2*ring.trace(ring.mul(ar,u))) % 8
                     for i,u in enumerate(e)]
        self.offset = sum(((self.gram[i][i]+ring.trace(ring.mul(ar,u))) & 1) << i
                          for i,u in enumerate(e))
        self.inverse = inverse([sum((v & 1) << j for j,v in enumerate(row))
                                for row in self.gram])

    def amplitude(self, word):
        check_word(word,2*self.n)
        u = matvec(self.inverse, (word >> self.n) ^ self.offset)
        ones = list(bits(u))
        angle = sum(self.diag[i] for i in ones) + 4*parity(word & u)
        angle += 2*sum(self.gram[i][j] for i,j in combinations(ones,2))
        return ROOT[angle % 8].scale(Fraction(1,1 << self.n))

    def probability(self, word):
        check_word(word,2*self.n)
        return ONE.scale(Fraction(1,1 << (2*self.n)))

    def sample(self, getbits=randbits):
        return getbits(2*self.n)


def trace_coordinates(field):
    """Columns y_phys -> beta with dot(y_phys,x)=Tr(beta*x)."""
    n = field.degree
    if isinstance(field, BinaryField):
        if n > 2001:
            return TraceDualColumns(field)
        # Euler's dual basis is given by the coefficients of
        # F(T) / ((T - alpha) F'(alpha)). Apply synthetic division to the
        # scaled coefficients directly, so each step only multiplies by alpha.
        modulus = field.modulus
        derivative = sum(1 << (k - 1) for k in bits(modulus) if k & 1)
        scale = field.inv(derivative)
        dual = [0] * n
        dual[-1] = value = scale
        high = 1 << n
        for j in range(n - 1, 0, -1):
            value <<= 1
            if value & high:
                value ^= modulus
            if (modulus >> j) & 1:
                value ^= scale
            dual[j - 1] = value
        return dual

    # In a tower power basis, Gram block (r,c) depends only on r+c.
    # Pack each distinct block once, evaluating trace as a binary functional.
    # An arbitrary packed basis is covered by the single-block case.
    width = field.base.degree if isinstance(field, ExtensionField) else n
    blocks = n // width
    trace_mask = sum(field.trace(1 << i) << i for i in range(n))
    columns = [0] * width
    for s in range(2 * blocks - 1):
        left = min(s, blocks - 1) * width
        right = s * width - left
        for j in range(width):
            for i in range(j + 1):
                product = field.mul(1 << (left + i), 1 << (right + j))
                if parity(trace_mask & product):
                    columns[j] |= 1 << (s * width + i)
                    columns[i] |= 1 << (s * width + j)
    mask = (1 << n) - 1
    return inverse([(column >> shift) & mask for shift in range(0, n, width)
                    for column in columns])


def quadratic_sum(linear, neighbors):
    """Sum (-1)^Q by eliminating an adjacent pair (x,y) at a time."""
    n = len(neighbors)
    active = (1 << n)-1
    sign = 0
    pairs = 0
    neighbors = neighbors.copy()
    while True:
        i = next((k for k in bits(active) if neighbors[k] & active), None)
        if i is None:
            if active & linear:
                return 0
            return (-1 if sign else 1) << (n-pairs)
        j = next(bits(neighbors[i] & active))
        active ^= (1 << i) | (1 << j)
        a,b = neighbors[i] & active, neighbors[j] & active
        ai,bj = linear >> i & 1, linear >> j & 1
        sign ^= ai*bj
        linear ^= (b if ai else 0) ^ (a if bj else 0) ^ (a & b)
        for k in bits(a):
            neighbors[k] ^= b
        for k in bits(b):
            neighbors[k] ^= a
        pairs += 1


class SCode:
    """Arbitrary S-parity rows. Coefficients are powers of i (modulo four)."""
    def __init__(self,width,gates):
        self.width = width
        self.linear = [0]*width
        self.cross = [0]*width
        gates = list(gates)
        for mask,k in gates:
            check_word(mask,width)
            for i in bits(mask):
                self.linear[i] = (self.linear[i]+k)%4
                if k & 1:
                    self.cross[i] ^= mask ^ (1 << i)
        polar = [row | ((k & 1) << i) for i,(row,k) in enumerate(zip(self.cross,self.linear))]
        radical = Span(polar).kernel
        equations = Span([characters(radical,1 << i) for i in range(width)])
        rhs = sum(((sum(k*parity(h & mask) for mask,k in gates)%4)//2) << j
                  for j,h in enumerate(radical))
        self.offset = equations.solve(rhs)
        self.free = equations.kernel

    def amplitude(self,word):
        check_word(word,self.width)
        linear = [(k+2*(word >> i & 1))%4 for i,k in enumerate(self.linear)]
        cross = self.cross.copy()
        active = (1 << self.width)-1
        factor = ONE
        while True:
            i = next((j for j in bits(active) if linear[j] & 1),None)
            if i is None:
                break
            k = linear[i]
            factor = factor*(ONE+ROOT[2*k])
            active ^= 1 << i
            mask = cross[i] & active
            for j in bits(mask):
                linear[j] = (linear[j]-k)%4
                cross[j] ^= mask ^ (1 << j)
        sites = list(bits(active))
        def compress(mask):
            return sum((mask >> j & 1) << i for i,j in enumerate(sites))
        sign = quadratic_sum(sum((linear[j]//2) << i for i,j in enumerate(sites)),
                             [compress(cross[j]) for j in sites])
        return factor.scale(Fraction(sign,1 << self.width))

    def probability(self,word):
        return self.amplitude(word).norm2()

    def sample(self,getbits=randbits):
        return self.offset ^ matvec(self.free,getbits(len(self.free)))


class PowerWalsh:
    """Carlitz x^3 or odd-degree Kasami x^13, from the field presentation."""
    def __init__(self, modulus, a, exponent=13):
        self.field = f = BinaryField(modulus)
        self.n = n = f.degree
        check_word(a,n)
        if exponent not in (3,13) or (exponent == 13 and n % 2 == 0):
            raise ValueError("expected x^3 or odd-degree Kasami x^13")
        self.a = a
        # Simultaneously cache the polar coefficients in field-valued form.
        e0,e1 = (65,5) if exponent == 13 else (3,1)
        self.exponent = exponent
        def values(x):
            return f.trace(f.mul(a,f.pow(x,e0))), f.pow(x,e1)
        self.single = [values(1 << i) for i in range(n)]
        self.cross = []
        for i,j in combinations(range(n),2):
            c,v = values((1 << i) ^ (1 << j))
            ci,vi = self.single[i]
            cj,vj = self.single[j]
            self.cross.append((i,j,c ^ ci ^ cj,v ^ vi ^ vj))

    def walsh(self,y):
        check_word(y,self.n)
        # The polar table stores field words. Pull the physical character
        # back by evaluating y directly against the field word u^5 (or u).
        linear = sum((c ^ parity(y & v)) << i for i,(c,v) in enumerate(self.single))
        neighbors = [0]*self.n
        for i,j,c,v in self.cross:
            if c ^ parity(y & v):
                neighbors[i] |= 1 << j
                neighbors[j] |= 1 << i
        return quadratic_sum(linear,neighbors)

    def amplitude(self,y):
        return Fraction(self.walsh(y),1 << self.n)

    def probability(self,y):
        return self.amplitude(y)**2

    def sample(self,getbits=randbits):
        if not self.a:
            return 0
        # Carlitz has radical dimension <=2; odd Kasami is almost bent.
        envelope_bits = self.n + (1 if self.n % 2 else 2)
        while True:
            y = getbits(self.n)
            if getbits(envelope_bits) < self.walsh(y)**2:
                return y


def _poly_powers(ring, poly, limit):
    """Sparse Laurent powers through limit in one or two formal variables."""
    dim = len(next(iter(poly)))
    powers = [{(0,)*dim: 1}]
    for _ in range(limit):
        row = {}
        for v,c in powers[-1].items():
            for w,d in poly.items():
                key = tuple(x+y for x,y in zip(v,w))
                row[key] = ring.add(row.get(key,0),ring.mul(c,d))
        powers.append({key:c for key,c in row.items() if c})
    return powers


def _torus_moments(ring, digits, limit, folded):
    """All power sums of the lifted trace on nonzero Teichmueller elements.

    In folded mode Y=X^(2^s), n=2s+1; the two carry chains close with
    (last_x,last_y)=(first_y,2*first_x). No field-element loop is used.
    """
    from itertools import product
    dim = 2 if folded else 1
    powers = [_poly_powers(ring,poly,limit) for poly in digits]
    # All factors together use at most 'limit' monomials. Sharp integer
    # bounds on the remaining weighted exponents prune empty carry paths.
    extrema = [[(0,0)]*dim for _ in range(len(digits)+1)]
    for i in reversed(range(len(digits))):
        for j in range(dim):
            lo,hi = extrema[i+1][j]
            coord = [e[j] for e in digits[i]]
            extrema[i][j] = min(2*lo,min(coord)),max(2*hi,max(coord))
    span = 1 << len(digits)
    period = (1 << ring.n)-1
    if folded:
        max_total = max((e[0]+span*e[1]) << i for i,row in enumerate(digits) for e in row)
        max_x = limit*max_total//period
        max_y = (limit*extrema[0][0][1]+max_x)//span
        starts = product(range(max_x+1),range(max_y+1))
    else:
        lo,hi = extrema[0][0]
        starts = ((i,) for i in range(-((-lo*limit)//period),hi*limit//period+1))
    # Index a digit polynomial by exponent parity. Only one of the four
    # bins can follow a given carry. A zero second coordinate covers the
    # ordinary (unfolded) recurrence with the same transition rule.
    layers = []
    for table in powers[:-1]:
        layer = []
        for row in table:
            bins = [[] for _ in range(4)]
            for e,coeff in row.items():
                x,y = e if folded else (e[0],0)
                bins[(x & 1)+2*(y & 1)].append((x,y,coeff))
            layer.append(bins)
        layers.append(layer)
    multinomial = [[comb(used+k,k) for k in range(limit-used+1)]
                   for used in range(limit+1)]
    moments = [0]*(limit+1)
    for start in starts:
        x0,y0 = start if folded else (start[0],0)
        end_x,end_y = (y0,2*x0) if folded else (x0,0)
        states = {(x0,y0,0):1}
        for i,layer in enumerate(layers):
            nxt = {}
            steps_left = len(digits)-1-i
            tx,ty = end_x << steps_left,end_y << steps_left
            lx,hx = extrema[i+1][0]
            ly,hy = extrema[i+1][1] if folded else (0,0)
            # Each unused monomial must fit inside the remaining exponent box.
            boxes = [(tx-hx*left,tx-lx*left,ty-hy*left,ty-ly*left)
                     for left in range(limit+1)]
            for (x,y,used),weight in states.items():
                kind = (x & 1)+2*(y & 1)
                for k,factor in enumerate(multinomial[used]):
                    low_x,high_x,low_y,high_y = boxes[limit-used-k]
                    weight_k = ring.scale(weight,factor)
                    for ex,ey,coeff in layer[k][kind]:
                        cx,cy = (x+ex)//2,(y+ey)//2
                        if low_x <= cx <= high_x and low_y <= cy <= high_y:
                            key = cx,cy,used+k
                            nxt[key] = ring.add(nxt.get(key,0),ring.mul(weight_k,coeff))
            states = {key:value for key,value in nxt.items() if value}
        # The final exponent is forced by the two end conditions.
        for (x,y,used),weight in states.items():
            e = (2*end_x-x,2*end_y-y) if folded else (2*end_x-x,)
            for k,factor in enumerate(multinomial[used]):
                coeff = powers[-1][k].get(e)
                if coeff:
                    term = ring.scale(ring.mul(weight,coeff),factor)
                    moments[used+k] = ring.add(moments[used+k],term)
    q = 1 << ring.n
    result = []
    for v in moments:
        if v >> ring.stride:
            raise ArithmeticError("torus moment failed Frobenius descent")
        result.append((q-1)*v & ring.mask)
    return result


def _trace_character(field, terms, order=2, *, welch=False, coordinate_bound=None):
    """Unnormalized sum on the torus. Terms are (exponent, residue, multiplier).

    Each coefficient is multiplier times a Teichmueller lift. order=2,4,8.
    For Welch, the monomial 2^s+3 has a dedicated two-coordinate carry graph.
    """
    n = field.degree
    p = (n+1)//2+2 if welch else n+2
    if coordinate_bound is not None:
        p = min(p,coordinate_bound.bit_length()+1)
    ramification = order//2
    limit = ramification*p-1
    facts = [factorial(j) for j in range(limit+1)]
    lost = limit-limit.bit_count()
    ring = LiftRing(field,p+lost)
    conj = {}
    for _,c,_ in terms:
        if c not in conj:
            vals = [ring.teich(c)]
            for i in range(1,n):
                vals.append(ring.mul(vals[-1],vals[-1]))
            conj[c] = vals
    digits = [{} for _ in range(n//2 if welch else n)]
    for i in range(n):
        for d,c,m in terms:
            if not c or not m:
                continue
            if welch:
                s = n//2
                if i < s:
                    slot = i
                    e = (6,2) if d != 1 else (2,0)
                elif i < 2*s:
                    slot = i-s
                    e = (1,6) if d != 1 else (0,2)
                else:
                    slot = 0
                    e = (3,1) if d != 1 else (1,0)
            else:
                slot,e = i,(d,)
            row = digits[slot]
            row[e] = ring.add(row.get(e,0),ring.scale(conj[c][i],m))
    if not digits[0]:
        return ONE.scale((1 << n)-1)
    moments = _torus_moments(ring,digits,limit,welch)
    # Newton interpolation of zeta^T. Convert powers to falling powers and
    # divide by j! only after retaining its exact 2-adic guard precision.
    modulus = 1 << p
    coeff = [1]
    step = ROOT[8//order]-ONE
    weight,answer = ONE,ZERO
    for j in range(limit+1):
        num = sum(a*b for a,b in zip(coeff,moments)) & ring.mask
        v = j-j.bit_count()
        if num % (1 << v):
            raise ArithmeticError("nonintegral summed binomial coefficient")
        value = (num >> v)*pow(facts[j] >> v,-1,modulus) % modulus
        answer = answer + weight.scale(value)
        weight = weight*step
        coeff = [-j*coeff[0]]+[coeff[i-1]-j*coeff[i] for i in range(1,j+1)]+[1]
    return Cyclo(tuple(((x+modulus//2) % modulus)-modulus//2 for x in answer.c))


class TeichFourier:
    """Tr([a][x]^d) on the Teichmueller section, optionally plus Tr([b][x]).

    Fixed d in {1,3,7,11,13}; order=2,4,8. A nonzero leading unit is required.
    welch=True selects the genuine varying Welch exponent for odd n>=5.
    """
    def __init__(self, modulus,a,d=3,order=8,b=0,*,welch=False):
        self.field = f = BinaryField(modulus)
        self.n = n = f.degree
        check_word(a,n)
        check_word(b,n)
        if not a or order not in (2,4,8) or (d == 1 and b):
            raise ValueError("expected a unit leading term and supported order")
        if welch:
            if n < 5 or not n % 2 or order != 2:
                raise ValueError("Welch requires odd degree >=5 and order two")
            d = (1 << (n//2))+3
        elif d not in (1,3,7,11,13):
            raise ValueError("uncertified exponent")
        self.a,self.b,self.d,self.order,self.welch = a,b,d,order,welch
        self.dual = trace_coordinates(f)

    def amplitude(self,word):
        check_word(word,self.n)
        y = matvec(self.dual,word)
        terms = [(self.d,self.a,1),(1,self.b,1),(1,y,self.order//2)]
        if self.d == 1 and self.order == 2:
            return ONE if y == self.a else ZERO
        # Each cyclotomic coordinate is a normalized sum of the four odd
        # Galois conjugates. All obey the same complete-sum Weil bound.
        envelope = self.d*self.order//2-1
        bound = None if self.welch else isqrt((envelope**2) << self.n)+1
        torus = _trace_character(self.field,terms,self.order,welch=self.welch,
                                 coordinate_bound=bound)
        return (ONE+torus).scale(Fraction(1,1 << self.n))

    def probability(self,word):
        return self.amplitude(word).norm2()

    def sample(self,getbits=randbits):
        q = 1 << self.n
        if self.d == 1 and self.order == 2:
            return Span(self.dual).solve(self.a)
        bound = 2 if self.welch else (self.d*self.order//2-1)**2
        while True:
            y = getbits(self.n)
            if coin(self.probability(y).scale(q),ONE.scale(bound),getbits):
                return y


class CurveCenter:
    """Tr(a*z^d + z*sum(u_i*v_i)); physical word order z,u,v.

    The nonzero center gives an Artin-Schreier Laurent polynomial with a
    simple inverse term. Unbounded rank, fixed d in {3,7,11,13}.
    """
    def __init__(self,modulus,a,d,rank=1):
        self.field = f = BinaryField(modulus)
        self.n = f.degree
        check_word(a,self.n)
        if not a or d not in (3,7,11,13) or not isinstance(rank,int) or rank < 1:
            raise ValueError("invalid center polynomial or rank")
        self.a,self.d,self.rank = a,d,rank
        self.m = self.n*rank
        self.dual = trace_coordinates(f)
        self.pure = PowerWalsh(modulus,a,d) if d == 3 or (d == 13 and self.n%2) else None

    def dot(self,u,v):
        c = 0
        mask = (1 << self.n)-1
        for i in range(self.rank):
            a = matvec(self.dual,(u >> (i*self.n)) & mask)
            b = matvec(self.dual,(v >> (i*self.n)) & mask)
            c ^= self.field.mul(a,b)
        return c

    def coefficient(self,y,u,v,c):
        if c == 0 and self.pure is not None:
            torus = self.pure.walsh(y)-1
        else:
            gamma = matvec(self.dual,y)
            torus = _trace_character(self.field,[(self.d,self.a,1),(1,gamma,1),(-1,c,1)]).c[0]
        return torus + ((1 << self.m) if not (u or v) else 0)

    def amplitude(self,word):
        check_word(word,self.n+2*self.m)
        y = word % (1 << self.n)
        u = (word >> self.n) % (1 << self.m)
        v = word >> (self.n+self.m)
        return Fraction(self.coefficient(y,u,v,self.dot(u,v)),1 << (self.n+self.m))

    def probability(self,word):
        return self.amplitude(word)**2

    def sample(self,getbits=randbits):
        q = 1 << self.n
        u,v = (getbits(self.m),getbits(self.m)) if getbits(self.n) else (0,0)
        c = self.dot(u,v)
        # When c=0 deleting z=0 changes the complete Weil bound by at most 1.
        bound = 4 << (2*self.m) if not (u or v) else (self.d+1)**2*q
        while True:
            y = getbits(self.n)
            value = self.coefficient(y,u,v,c)
            if getbits(bound.bit_length()) < value*value:
                return y | (u << self.n) | (v << (self.n+self.m))


def characters(forms,word):
    return sum(parity(f & word) << j for j,f in enumerate(forms))


def _section(forms,n):
    columns = [characters(forms,1 << i) for i in range(n)]
    span = Span(columns)
    return [span.solve(1 << i) for i in range(len(forms))]


def _center_spectrum(terms,n,width):
    """Recover a compressed center-only cubic from its ANF derivatives."""
    def f(x):
        return sum((m & x) == m for m in terms) & 1
    third = defaultdict(int)
    for m in terms:
        if m.bit_count() == 3:
            for i,j in combinations(bits(m),2):
                pair = (1 << i) | (1 << j)
                third[pair] ^= m ^ pair
    rows = Span(third.values()).basis
    limit = max(3,width.bit_length())
    if len(rows) > limit:
        raise ValueError("center bridge exceeds the character budget")
    section = _section(rows,n)
    def residual(x):
        return f(x) ^ f(matvec(section,characters(rows,x)))
    # The alternating third derivative factors through rows, so this
    # residual has degree at most two.
    single = [residual(1 << i) for i in range(n)]
    polar = [0]*n
    for i,j in combinations(range(n),2):
        if residual((1 << i) | (1 << j)) ^ single[i] ^ single[j]:
            polar[i] |= 1 << j
            polar[j] |= 1 << i
    rows = Span(rows+polar).basis
    if len(rows) > limit:
        raise ValueError("center bridge exceeds the character budget")
    section = _section(rows,n)
    # f(x)+f(Px) now has degree <=1 and vanishes at the origin.
    linear = sum((f(1 << i) ^ f(matvec(section,characters(rows,1 << i)))) << i
                 for i in range(n))
    values = [(-1)**f(matvec(section,s)) for s in range(1 << len(rows))]
    size = len(values)
    out = []
    for t in range(size):
        numerator = sum(v*(-1)**parity(s&t) for s,v in enumerate(values))
        if numerator:
            out.append((matvec(rows,t) ^ linear,Fraction(numerator,size)))
    return out


class MultiCenter:
    """Two field centers hidden in one binary center register, with a phase bridge.

    Raw diagonal gates lie between complete H layers. Contiguous registers
    have order center, left1, right1, left2, right2. No field bases, moduli,
    center split or product labels are supplied. Leaf sizes may be inferred.
    """
    @classmethod
    def recognize(cls,width,gates,leaf_sizes=None):
        terms = set()
        for name,*wires in gates:
            if (len(wires) != {"Z":1,"CZ":2,"CCZ":3}.get(name) or
                len(set(wires)) != len(wires) or any(not 0 <= i < width for i in wires)):
                raise ValueError("invalid diagonal gate")
            terms.symmetric_difference_update([sum(1 << i for i in wires)])
        candidates = ([leaf_sizes] if leaf_sizes is not None else
                      ((a,b) for a in range(1,width//2) for b in range(1,width//2-a+1)))
        for m1,m2 in candidates:
            nc = width-2*(m1+m2)
            if min(nc-1,m1,m2) <= 0:
                continue
            try:
                return cls(width,nc,(m1,m2),terms)
            except ValueError:
                continue
        return None

    def __init__(self,width,nc,sizes,terms):
        self.width,self.nc = width,nc
        center_mask = (1 << nc)-1
        external = {m for m in terms if m & ~center_mask}
        self.bridge = _center_spectrum(terms-external,nc,width)
        self.cores = []
        forms = []
        offset = nc
        for m in sizes:
            mask = (1 << m)-1
            subset = {v for v in external if v & (mask << offset)}
            external -= subset
            slices = [0]*nc
            for v in subset:
                z,l,r = v & center_mask,(v >> offset) & mask,(v >> (offset+m)) & mask
                if v.bit_count() != 3 or not (z and l and r):
                    raise ValueError("invalid leaf interaction")
                slices[z.bit_length()-1] ^= 1 << ((l.bit_length()-1)*m+r.bit_length()-1)
            basis = Span(slices).basis
            n = len(basis)
            if not n or m%n:
                raise ValueError("invalid center quotient")
            span = Span(basis)
            coords = [span.solve(s) for s in slices]
            block_forms = [sum((v >> j & 1) << i for i,v in enumerate(coords))
                           for j in range(n)]
            local = [(1 << j) | (1 << (n+k//m)) | (1 << (n+m+k%m))
                     for j,v in enumerate(basis) for k in bits(v)]
            core = FieldFourier.from_phase(n+2*m,local,
                            (range(n),range(n,n+m),range(n+m,n+2*m)))
            if core is None:
                raise ValueError("tensor failed the field-action certificate")
            self.cores.append((core,n,m,offset,len(forms)))
            forms += block_forms
            offset += 2*m
        if external or len(forms) != nc or len(Span(forms).basis) != nc:
            raise ValueError("uncovered gates or dependent center quotients")
        self.forms = forms
        self.form_span = Span(forms)

    def base(self,word):
        labels = self.form_span.solve(word % (1 << self.nc))
        amp = Fraction(1)
        for core,n,m,offset,start in self.cores:
            z = (labels >> start) % (1 << n)
            leaves = (word >> offset) % (1 << (2*m))
            amp *= Fraction(core.signed_word(z | (leaves << n)),1 << (n+m))
        return amp

    def amplitude(self,word):
        check_word(word,self.width)
        return sum(weight*self.base(word ^ shift) for shift,weight in self.bridge)

    def probability(self,word):
        return self.amplitude(word)**2

    @staticmethod
    def _draw_core(core,n,m,getbits):
        # Unlimited, exact version of Goal 44's three conditional sectors.
        a,b = (getbits(m),getbits(m)) if getbits(n) else (0,0)
        c = core.dot(a,b)
        if not c and (a or b):
            y = 0
            if not getbits(n):
                while not y:
                    y = getbits(n)
        else:
            while True:
                y = getbits(n)
                value = core.coefficient(y,a,b,c)
                if getbits((n if c else 2*m)+2) < value**2:
                    break
        return core.decode(y,a,b)

    def sample(self,getbits=randbits):
        # Select a translate with probability proportional to |Fourier weight|.
        den = max(b.denominator for _,b in self.bridge)
        weights = [int(abs(b)*den) for _,b in self.bridge]
        total = sum(weights)
        while True:
            ticket = getbits((total-1).bit_length())
            if ticket >= total:
                continue
            for (shift,_),w in zip(self.bridge,weights):
                if ticket < w:
                    break
                ticket -= w
            word = shift
            for core,n,m,offset,start in self.cores:
                v = self._draw_core(core,n,m,getbits)
                word ^= matvec(self.forms[start:start+n],v % (1 << n))
                word ^= (v >> n) << offset
            values = [self.base(word ^ t) for t,_ in self.bridge]
            amp = sum(v*b for v,(_,b) in zip(values,self.bridge))
            envelope = Fraction(total,den)*sum(abs(b)*v*v for v,(_,b) in zip(values,self.bridge))
            if coin(ONE.scale(amp*amp),ONE.scale(envelope),getbits):
                return word


class RecognizedCurve:
    """Recover the field, all three bases and the center coefficient from gates.

    The supplied register sizes are n,m,m. The center polynomial is certified
    by agreement on all inputs of weight <=3 (unisolvent for binary cubics).
    """
    @classmethod
    def recognize(cls,n,m,gates,exponents=(3,7,11,13)):
        if n < 1 or m < 1 or m % n:
            raise ValueError("invalid tripartite layout")
        width = n+2*m
        terms = set()
        for name,*wires in gates:
            if (len(wires) != {"Z":1,"CZ":2,"CCZ":3}.get(name) or
                len(set(wires)) != len(wires) or any(not 0 <= i < width for i in wires)):
                raise ValueError("invalid diagonal gate")
            terms.symmetric_difference_update([sum(1 << i for i in wires)])
        center = {v for v in terms if v < 1 << n}
        cross = terms-center
        if any(v.bit_count() != 3 for v in cross):
            return None
        core = FieldFourier.from_phase(width,cross,(range(n),range(n,n+m),range(n+m,width)))
        if core is None:
            return None
        f = core.field
        dual = trace_coordinates(f)
        gram = inverse(dual)
        tests = []
        for k in range(1,min(3,n)+1):
            for sites in combinations(range(n),k):
                x = sum(1 << i for i in sites)
                z = matvec(dual,characters(core.output_maps[0],x))
                tests.append((z,sum((v & x) == v for v in center) & 1))
        target = sum(b << i for i,(_,b) in enumerate(tests))
        for d in exponents:
            if d not in (3,7,11,13):
                raise ValueError("unsupported center exponent")
            eqs = [matvec(gram,f.pow(z,d)) for z,_ in tests]
            span = Span([sum((v >> j & 1) << i for i,v in enumerate(eqs))
                         for j in range(n)])
            rem,a = span.reduce(target)
            if rem == 0 and a:
                return cls(core,CurveCenter(core.modulus,a,d,m//n),gram)
        return None

    def __init__(self,core,curve,gram):
        self.core,self.curve,self.gram = core,curve,gram

    def amplitude(self,word):
        c = self.curve
        check_word(word,c.n+2*c.m)
        label = matvec(self.core.inverse_map,word)
        gamma = label % (1 << c.n)
        a = (label >> c.n) % (1 << c.m)
        b = label >> (c.n+c.m)
        value = c.coefficient(matvec(self.gram,gamma),a,b,self.core.dot(a,b))
        return Fraction(value,1 << (c.n+c.m))

    def probability(self,word):
        return self.amplitude(word)**2

    def sample(self,getbits=randbits):
        c = self.curve
        word = c.sample(getbits)
        label = sum(matvec(c.dual,(word >> i) % (1 << c.n)) << i
                    for i in range(0,c.n+2*c.m,c.n))
        return self.core.decode(label % (1 << c.n),(label >> c.n) % (1 << c.m),
                                label >> (c.n+c.m))


def sample_tv(model, accuracy_bits, getbits=randbits):
    """Worst-case polynomial-time draw with TV <= 2^-accuracy_bits.

    Interrupt one exact run after a fair-bit call budget. The report gives a
    uniform bound on its remaining expected calls even inside an active trial.
    """
    if type(accuracy_bits) is not int or accuracy_bits < 1:
        raise ValueError("accuracy_bits must be a positive integer")
    if isinstance(model, DualCode):
        bound = (len(model.local)+1)*(len(model.dual)+1)
    elif isinstance(model, SquareCode):
        bound = len(model.shifts)**2
    elif isinstance(model, MultiCenter):
        bound = len(model.bridge)
    elif isinstance(model, PowerWalsh):
        bound = 4
    elif isinstance(model, TeichFourier):
        bound = 2 if model.welch else max(1,(model.d*model.order//2-1)**2)
    elif isinstance(model, (CurveCenter,RecognizedCurve)):
        d = model.d if isinstance(model,CurveCenter) else model.curve.d
        bound = 4*(d+1)**2
    elif isinstance(model, (RingQuadratic,SCode)):
        bound = 1
    else:
        raise TypeError("unknown sampler")
    remaining = 256*(bound+1)*accuracy_bits

    class BudgetExhausted(Exception):
        pass

    def capped(k):
        nonlocal remaining
        if not remaining:
            raise BudgetExhausted
        remaining -= 1
        return getbits(k)
    try:
        return model.sample(capped)
    except BudgetExhausted:
        return 0
