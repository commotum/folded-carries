"""Exact backward-pruned Welch carry schedule.

The min-plus costs, degree recursion, and dual-number liveness pass below
follow Plan in verify_subquadratic_doubling.py. Only the resulting compact
integer program crosses the native ABI.
"""

from array import array
from collections import defaultdict
from dataclasses import dataclass
from functools import lru_cache
from itertools import product
from operator import index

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
        del costs  # Release the recursive closure's reference to the full planner.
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


@dataclass(frozen=True)
class CompiledPlan:
    words: array
    # Each row records (segment length, observed scalar registers, products).
    levels: tuple
    scheduled_products: int
    bulk_products: int


@lru_cache(maxsize=12)
def compile_plan(n, signed=True):
    """Translate each live A/B register to one dense slot in its level.

    All costs, counts and offsets use Python integers. Only the final schedule
    uses int32_t words. Its indices address registers, never coefficients.
    """
    n = index(n)
    if not 5 <= n < 1 << 28 or n % 2 == 0:
        raise ValueError("degree must be odd, >= 5 and fit the native even-type period")
    if index(signed) not in (0, 1):
        raise ValueError("signed must be a Boolean mode")
    plan = Plan(n, signed)
    used = [sorted(indices) for indices in plan.used]
    recipe_ids = [{r: i for i, r in enumerate(indices)} for indices in used]
    keys_by_length = defaultdict(list)
    for key in plan.schedule:
        keys_by_length[key[0]].append(key)

    words = array("i", [len(keys_by_length), *map(len, used), 0])
    if words.itemsize != 4:
        raise RuntimeError("native plan ABI requires 32-bit signed int")
    local_count = 0
    for seam, indices in enumerate(used):
        prefixes = set()
        for r in indices:
            _, _, _, v, ms = plan.letters[seam][r]
            words.extend([v, *ms])
            labels = tuple(i for i, m in enumerate(ms) for _ in range(m))
            prefixes.update(labels[:end] for end in range(2, len(labels)+1))
            local_count += 3 in ms
        local_count += len(prefixes)

    # array('i') checks every narrowing, including negative terminal sentinels.
    missing = -1
    slots = {}
    levels = []
    bulk_products = 0
    for length in sorted(keys_by_length):
        split = plan.cut.get(length, 0)
        words.extend([length, split, length-split if split else 0, 0])
        count_word = len(words)-1
        count = products = 0
        for key in sorted(keys_by_length[length]):
            terms = plan.schedule[key]
            components = [[], []]
            if length == 1:
                for v, r in terms:
                    components[v].append(recipe_ids[0][r])
            else:
                for left, right, aa, ba, ab in terms:
                    ls, rs = slots[left], slots[right]
                    if aa:
                        components[0].extend((ls[0], rs[0]))
                    if ba:
                        components[1].extend((ls[1], rs[0]))
                    if ab:
                        components[1].extend((ls[0], rs[1]))
            key_slots = [missing, missing]
            for v, operands in enumerate(components):
                if operands:
                    num_terms = len(operands) if length == 1 else len(operands)//2
                    words.append(num_terms)
                    words.extend(operands)
                    key_slots[v] = count
                    count += 1
                    if length > 1:
                        products += num_terms
            slots[key] = key_slots
        words[count_word] = count
        levels.append((length, count, products))
        bulk_products += products

    words.append(len(plan.wires))
    for slot, valuation, r, key in plan.wires:
        words.extend((slot, valuation, recipe_ids[1][r], *slots[key]))
    total = bulk_products + local_count + len(plan.wires) + 1 + int(signed)
    words[3] = total
    return CompiledPlan(words, tuple(levels), total, bulk_products)
