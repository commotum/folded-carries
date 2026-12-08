"""Constant-box Welch planner and local power recipes (see welch_automaton_spec.md)."""

from collections import defaultdict
from functools import lru_cache
from math import comb

BULK = ((6, 2), (2, 0), (1, 6), (0, 2))
SEAM = BULK + ((3, 1), (1, 0))


def degree_caps(h, s):
    """Sharp (seam, bulk) local degree limits; s=0 is support and s=1 is signed."""
    if type(h) is not int or h < 2 or type(s) is not int or s not in (0, 1):
        raise ValueError("expected integer h >= 2 and s in {0,1}")
    seam = 2 if h == 2 else 4 if h >= 6 and h % 2 == 0 else 3
    bulk = 2 if h in (2, 3, 5) else 3
    return seam + 2 * s, bulk + 2 * s


@lru_cache(maxsize=None)
def _recipe_table(vectors, cap):
    # Dict insertion order preserves first encounter within each degree.
    parents = [()]
    bins = defaultdict(list)
    bins[0, 0].append((0, 0, 0, 0))
    level = {(0, 0): 0}
    for k in range(1, cap + 1):
        sums = defaultdict(list)
        for (x, y), parent in level.items():
            for digit, (dx, dy) in enumerate(vectors):
                sums[x + dx, y + dy].append((parent, digit))
        level = {}
        for (x, y), terms in sums.items():
            recipe = len(parents)
            parents.append(terms)
            level[x, y] = recipe
            bins[x % 2, y % 2].append((k, x, y, recipe))
    return parents, bins


def welch_recipes(h, s):
    """The two shared, read-only parent lists in DigitGraph recipe ID order."""
    seam, bulk = degree_caps(h, s)
    return _recipe_table(SEAM, seam)[0], _recipe_table(BULK, bulk)[0]


def needed_recipes(recipes, edge_ids):
    """Return the positive ancestor closure in topological evaluation order."""
    needed = set(edge_ids)
    for node in range(len(recipes) - 1, 0, -1):
        if node in needed:
            needed.update(parent for parent, _ in recipes[node])
    needed.discard(0)
    return sorted(needed)


def _candidates(s):
    rows = ((range(1, 7),) * 3 if s == 0 else
            (range(1, 8), (1, 2, 3, 4, 5, 6, 8, 10, 11, 12),
             (1, 2, 3, 4, 5, 6, 7, 8, 9, 11), (2, 4, 6, 7, 8, 10, 12),
             (2, 4, 6), (2, 4, 6)))
    return ((x, y) for x, row in enumerate(rows, 1) for y in row)


@lru_cache(maxsize=None)
def _transitions(seam_cap, bulk_cap, s):
    # Number the (x,y,q) box once. A Python int represents a backward state set.
    bound = 6 * (1 + s)
    states = [(x, y, q) for x in range(1, bound + 1)
              for y in range(2, bound + 1, 2) for q in range(-1 - s, 4 + 2 * s)]
    ids = {v: i for i, v in enumerate(states)}
    flags = [1 << i for i in range(len(states))]

    def arcs(state, bins):
        x, y, q = state
        for k, dx, dy, recipe in bins[x % 2, y % 2]:
            dst = ids.get(((x + dx) // 2, (y + dy) // 2, q + k - 1))
            if dst is not None:
                yield dst, recipe, k

    bulk_bins = _recipe_table(BULK, bulk_cap)[1]
    bulk = [list(arcs(state, bulk_bins)) for state in states]
    reverse = [0] * len(states)
    for src, row in enumerate(bulk):
        for dst, _, _ in row:
            reverse[dst] |= flags[src]
    seam_bins = _recipe_table(SEAM, seam_cap)[1]
    starts = []
    for x, y in _candidates(s):
        target = sum(flags[ids[y, 2 * x, q]] for q in range(1, 2 + s))
        starts.append((target, list(arcs((x, y, 0), seam_bins))))
    return [q for _, _, q in states], flags, bulk, reverse, starts


def welch_layers(h, s):
    """Yield (slot, source count, dest size, edges) in native packing order.

    Edges carry (src, dst, recipe, j, k); their exact multiplier is binom(j,k).
    """
    q, flags, bulk, reverse, starts = _transitions(*degree_caps(h, s), s)
    terminal_size = h + 2 + s
    for i in range(h):
        yield i, 1, terminal_size if i == h - 1 else 1, [(0, 0, 0, 0, 0)]

    preimages = {}

    def preimage(mask):
        if mask not in preimages:
            pending, result = mask, 0
            while pending:
                bit = pending & -pending
                result |= reverse[bit.bit_length() - 1]
                pending ^= bit
            preimages[mask] = result
        return preimages[mask]

    layers = {}

    def interior(sources, allowed):
        key = sources, allowed
        if key not in layers:
            ids, template = {}, []
            for src, state in enumerate(sources):
                for dst, recipe, k in bulk[state]:
                    if flags[dst] & allowed:
                        compact = ids.setdefault(dst, len(ids))
                        template.append((src, compact, recipe, q[dst], k))
            layers[key] = tuple(ids), template
        return layers[key]

    for target, seam in starts:
        suffix = [target]
        for _ in range(1, h):
            suffix.append(preimage(suffix[-1]))
        ids, first = {}, []
        for dst, recipe, k in seam:
            if flags[dst] & suffix[-1]:
                first.append((0, ids.setdefault(dst, len(ids)), recipe, k, k))
        if not first:
            continue
        yield 0, 1, len(ids), first
        sources = tuple(ids)
        for i in range(1, h):
            destinations, template = interior(sources, suffix[h - 1 - i])
            last = i == h - 1
            edges = [(src, i + 1 + slack if last else dst, recipe, i + 1 + slack, k)
                     for src, dst, recipe, slack, k in template]
            yield i, len(sources), terminal_size if last else len(destinations), edges
            sources = destinations


def plan_welch_python(h, s):
    """Build ordinary DigitGraph paths with exact integer binomial factors."""
    degree_caps(h, s)
    graphs, used, live_states = [], [set() for _ in range(h)], 0
    for slot, count, size, edges in welch_layers(h, s):
        if slot == 0:
            graphs.append([])
        live_states += count
        used[slot].update(recipe for _, _, recipe, _, _ in edges)
        graphs[-1].append((size, [(src, dst, recipe, comb(j, k))
                                  for src, dst, recipe, j, k in edges]))
    return graphs, list(map(sorted, used)), live_states
