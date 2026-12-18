"""Check the BW0 entropy gap by exact integer comparison (no logarithms)."""

from fractions import Fraction
from math import prod


def exponential_of_entropy(*counts):
    """Return 2**(N H_0) for a histogram of N symbols."""
    n = sum(counts)
    return Fraction(n**n, prod(c**c for c in counts if c))


def main():
    transformed = exponential_of_entropy(247, 4873)
    # First-order empirical entropy is the sum of the two context entropies.
    context = (
        exponential_of_entropy(4928, 63)
        * exponential_of_entropy(64, 64)
    )
    ratio = transformed / context**2
    assert 2**196 < ratio < 2**197
    print("Exact entropy certificate: 196 < n H0(ranks) - 2 n H1(text) < 197.")


if __name__ == "__main__":
    main()
