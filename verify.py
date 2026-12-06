"""Finite checks of the tree parser, sparse words, binary phase code and prime map.

Run with Python 3. The infinite rank bounds and hardness reduction are
established by the proofs in the accompanying manuscript.
"""

from functools import cache
from itertools import product
from random import Random


LETTERS = ".#abc"
TOKENS = "01!"
SITES = tuple(3 * 2**j for j in range(24))
SITE_NUMBER = {site: i for i, site in enumerate(SITES)}
TRIPLES = ("000", "001", "010", "011", "100")
BLOCK = {
    letter: "110" + "0".join(triple) + "0"
    for letter, triple in zip(LETTERS, TRIPLES)
}


def words(alphabet, length):
    return ("".join(letters) for letters in product(alphabet, repeat=length))


def tree_contains(tree, node):
    if tree == "root":
        return not node
    if tree == "zero branch":
        return all(value == 0 for value in node)
    if tree == "finite fork":
        return node in {(), (0,), (1,), (1, 0)}
    if tree == "decreasing":
        return all(a > b for a, b in zip(node, node[1:]))
    raise ValueError(tree)


@cache
def legal_prefix(tree, word):
    """Parse left to right, including a possibly incomplete final block."""
    node = ()
    zeros = 0
    need_bit = False
    for i, token in enumerate(word):
        if token == "!":
            return all(char == "0" for char in word[i + 1 :])
        if need_bit:
            need_bit = False
        elif token == "0":
            zeros += 1
        else:
            node += (zeros,)
            if not tree_contains(tree, node):
                return False
            need_bit = True
            zeros = 0
    return True


def generated_prefixes(tree, depth):
    """Independently generate full blocks and all of their partial endings."""
    binary = set()

    def expand(node, base):
        for n in range(depth - len(base) + 1):
            pending = base + "0" * n
            binary.add(pending)
            child = node + (n,)
            if len(pending) < depth and tree_contains(tree, child):
                binary.add(pending + "1")
                if len(pending) + 2 <= depth:
                    for bit in "01":
                        expand(child, pending + "1" + bit)

    expand((), "")
    result = set(binary)
    for prefix in binary:
        for tail_length in range(depth - len(prefix)):
            result.add(prefix + "!" + "0" * tail_length)
    return result


def symbol_of_endpoint(prefix, site):
    if site == 0:
        return "#"
    j = SITE_NUMBER.get(site)
    if j is None:
        return "."
    data_index, within_group = divmod(j, 4)
    if within_group:
        return "abc"[within_group - 1]
    if data_index < len(prefix):
        return "ab"[int(prefix[data_index])]
    return "c" if data_index == len(prefix) else "a"


def possible_at(tree, word, start):
    constraints = {}
    for offset, letter in enumerate(word):
        site = start + offset
        if site == 0:
            if letter != "#":
                return False
            continue
        j = SITE_NUMBER.get(site)
        if j is None:
            if letter != ".":
                return False
        elif j % 4:
            if letter != "abc"[j % 4 - 1]:
                return False
        elif letter in "abc":
            constraints[j // 4] = TOKENS["abc".index(letter)]
        else:
            return False
    if not constraints:
        return True
    return any(
        legal_prefix(tree, prefix)
        and all(prefix[i] == value for i, value in constraints.items())
        for prefix in words(TOKENS, max(constraints) + 1)
    )


def sparse_accepts(tree, word):
    if "#" in word:
        return word.count("#") == 1 and possible_at(tree, word, -word.index("#"))
    if len(word) - word.count(".") <= 1:
        return True
    return any(possible_at(tree, word, start) for start in range(-len(word), 2 * len(word) + 1))


def endpoint_strings(tree):
    return sorted(
        u for u in generated_prefixes(tree, 3)
        if "!" not in u
    )


def direct_windows(samples, length):
    return {s[i : i + length] for s in samples for i in range(len(s) - length + 1)}


def check_tree(tree):
    generated = generated_prefixes(tree, 8)
    parser_checks = 0
    for length in range(9):
        for prefix in words(TOKENS, length):
            assert legal_prefix(tree, prefix) == (prefix in generated)
            parser_checks += 1

    endpoints = endpoint_strings(tree)
    # The reference interval contains all centered tests up to length 80,
    # large gaps, and remote isolated copies of each of a, b and c.
    samples = [
        "".join(symbol_of_endpoint(prefix, site) for site in range(-85, 1800))
        for prefix in endpoints
    ]
    rng = Random(913)
    sparse_checks = 0
    for length in (1, 2, 3, 4, 5, 9, 15, 30, 53, 80):
        reference = direct_windows(samples, length)
        tests = set(reference)
        if length <= 4:
            tests.update(words(LETTERS, length))
        else:
            for _ in range(90):
                word = list(rng.choice(sorted(reference)))
                word[rng.randrange(length)] = rng.choice(LETTERS)
                tests.add("".join(word))
        for word in tests:
            assert sparse_accepts(tree, word) == (word in reference), (tree, word)
        sparse_checks += len(tests)

    binaries = ["".join(BLOCK[c] for c in text) for text in samples]
    binary_checks = 0
    for length in range(1, 14):
        enough_letters = (length + 8) // 9 + 1
        abstract_words = [
            s for s in words(LETTERS, enough_letters) if sparse_accepts(tree, s)
        ]
        via_phases = set()
        for s in abstract_words:
            coded = "".join(BLOCK[c] for c in s)
            for phase in range(9):
                via_phases.add(coded[phase : phase + length])
        brute = direct_windows(binaries, length)
        assert via_phases == brute
        binary_checks += 2**length

    # Re-present columns in a different order, and displace their markers.
    labels = endpoints * 2
    target_labels = list(reversed(labels))
    offsets = [i % 11 - 5 for i in range(len(labels))]

    def target_color(column, k):
        site, phase = divmod(k - offsets[column], 9)
        return BLOCK[symbol_of_endpoint(target_labels[column], site)][phase]

    def block_occurs(column, start, letter):
        return all(target_color(column, start + i) == bit for i, bit in enumerate(BLOCK[letter]))

    used = set()
    mapped_tests = 0
    for u in labels:
        candidates = (
            (column, k)
            for column in range(len(target_labels)) for k in range(-5, 6)
            if (column, k) not in used and block_occurs(column, k, "#")
        )
        tests = [(9 * SITES[4 * i], "abc"[TOKENS.index(c)]) for i, c in enumerate(u + "!")]
        image = next(
            (j, k) for j, k in candidates
            if all(block_occurs(j, k + distance, letter) for distance, letter in tests)
        )
        used.add(image)
        column, origin = image
        assert target_labels[column] == u
        check_sites = list(range(-16, 60)) + [pos + dx for pos, _ in tests for dx in range(9)]
        for k in check_sites:
            site, phase = divmod(k, 9)
            assert target_color(column, origin + k) == BLOCK[symbol_of_endpoint(u, site)][phase]
        mapped_tests += len(check_sites)
    assert len({column for column, _ in used}) == len(labels)
    return parser_checks, sparse_checks, binary_checks, mapped_tests


def check_linear_example():
    for n in range(1, 221):
        singletons = {"0" * n}
        singletons.update("0" * i + "1" + "0" * (n - i - 1) for i in range(n))
        factors = set(singletons)
        for period in (2**j for j in range(1, 9)):
            motif = "1" + "0" * (period - 1)
            window = motif * ((n + 2 * period) // period)
            observed = {window[k : k + n] for k in range(period)}
            if period >= n:
                assert observed <= singletons
            factors.update(observed)
        assert len(factors) < 3 * n + 1
    return 220


if __name__ == "__main__":
    for a, b in product(LETTERS, repeat=2):
        word = BLOCK[a] + BLOCK[b]
        assert [i for i in range(len(word) - 1) if word[i : i + 2] == "11"] == [0, 9]
    print("Two-block synchronization checks: 25")
    for tree in ("root", "zero branch", "finite fork", "decreasing"):
        p, s, b, e = check_tree(tree)
        print(f"{tree}: {p} tree prefixes; {s} sparse words; {b} binary-word decisions; "
              f"{e} colors under matched prime embeddings.")
    print(f"Periodic approximation example: {check_linear_example()} lengths.")
    print("All finite checks passed.")
