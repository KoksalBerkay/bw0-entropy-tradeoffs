#!/usr/bin/env python3
"""Independent exact replay for the BWT order-one gap witness (no dependencies)."""
from collections import Counter

ZERO, ONE, MARKER = 1, 2, 0
RAW = [MARKER] + [ZERO] * 4864 + [ZERO, ONE] * 64 + [ONE, ZERO] * 64
SIZE = len(RAW)
REPAIRS = [(4871, 4872), (4875, 4876), (4877, 4878), (4973, 4974)]


def lf_map(last):
    frequency = Counter(last)
    cumulative = {}
    seen = Counter()
    start = 0
    for letter in sorted(frequency):
        cumulative[letter] = start
        start += frequency[letter]
    result = []
    for letter in last:
        result.append(cumulative[letter] + seen[letter])
        seen[letter] += 1
    return result


def make_witness():
    last = RAW[:]
    lf = lf_map(last)
    root = list(range(SIZE))

    def find(i):
        while root[i] != i:
            root[i] = root[root[i]]
            i = root[i]
        return i

    for i, j in enumerate(lf):
        root[find(i)] = find(j)
    initial_cycles = len({find(i) for i in range(SIZE)})
    assert initial_cycles == 4871
    moves = [(i - 1, i) for i in range(4866, 0, -1)] + REPAIRS
    for i, j in moves:
        assert j == i + 1 and last[i] != last[j]
        p, q = find(i), find(j)
        assert p != q
        root[p] = q
        last[i], last[j] = last[j], last[i]
        lf[i], lf[j] = lf[j], lf[i]
    assert len(moves) == initial_cycles - 1
    assert lf == lf_map(last)
    assert sorted(lf) == list(range(SIZE))
    assert last.index(MARKER) == 1
    return last, lf


def invert_lf(last, lf):
    i = last.index(MARKER)
    seen = set()
    letters = []
    for _ in last:
        assert i not in seen
        seen.add(i)
        letters.append(last[i])
        i = lf[i]
    assert i == last.index(MARKER)
    return letters[::-1]


def cyclic_bwt(text):
    # Independent use of the definition: sort cyclic rotations directly.
    word = bytes(text)
    order = sorted(range(len(word)), key=lambda i: word[i:] + word[:i])
    return [word[(i - 1) % len(word)] for i in order]


def main():
    last, lf = make_witness()
    original = invert_lf(last, lf)
    assert original.count(MARKER) == 1 and original[-1] == MARKER
    assert cyclic_bwt(original) == last

    table = Counter(zip(sorted(last), last))
    pairs = Counter(zip(original[1:] + original[:1], original))
    assert pairs == table
    assert (table[ZERO, ZERO], table[ZERO, ONE],
            table[ONE, ZERO], table[ONE, ONE]) == (4928, 63, 64, 64)
    assert table[MARKER, ONE] == table[ZERO, MARKER] == 1

    binary_last = [x for x in last if x != MARKER]
    switches = sum(a != b for a, b in zip(binary_last, binary_last[1:]))
    assert len(binary_last) == 5120 and switches == 247

    # n H_0(MTF) - 2 n H_1(T) > 196 bits at 247 MTF ones.
    # For 248 ones the MTF zero-order entropy is larger (k < n/2).
    p = 5120**5120 * 4928**9856 * 63**126
    q = 247**247 * 4873**4873 * 4991**9982
    assert p > (q << 452)

    # The other convention groups by predecessor (the columns), not follower.
    # Its context totals are 4992 and 127; the 64 cells contribute +1536 bits.
    q_forward = 247**247 * 4873**4873 * 4992**9984 * 127**254
    assert (p << 1351) > q_forward

    # Reproduce separately the conservative integer logarithm intervals.
    for d, lo in [(5120, 12321), (4928, 12266), (63, 5977),
                  (247, 7948), (4873, 12250), (4991, 12285)]:
        assert (1 << lo) <= d**1000 < (1 << (lo + 1))
    conservative_millibits = (
        5120 * 12321 + 9856 * 12266 + 126 * 5977
        - 247 * 7949 - 4873 * 12251 - 9982 * 12286 - 256000
    )
    assert conservative_millibits == 172940
    print("BWT: 4870 distinct-cycle merges; LF and direct rotation sort agree.")
    print("Length 5120; 247 switches; binary context counts ((4928,63),(64,64)).")
    print("Exact entropy gaps: >196 bits with backward contexts, >185 with forward.")


if __name__ == "__main__":
    main()
