"""Check the scalar consequences of the graph proof in ExtensionAt199.txt."""
from dataclasses import dataclass
from typing import Optional, Tuple


@dataclass(frozen=True)
class Step:
    page_cap: int
    retained: int
    general: int
    both_outside: Optional[int]
    one_inside: Optional[int]


def unrestricted_capacity(page_cap, edge_cap, h):
    """Upper bound on twice the outside size, or -1 for an impossible edge cap."""
    if edge_cap < 0:
        return -1
    return page_cap * edge_cap + min(2*h, edge_cap)


def replay(n, a, D=29) -> Tuple[bool, list]:
    """Return the contradiction status and its sequence of integer upper bounds."""
    h = D-a
    outside = n-D
    if min(a, h, outside) <= 0:
        return False, []
    if 2*(n-D+1) <= (h-1)*D:
        return False, []  # The augmentation inequality does not reach D.

    edge_budget = 2*h + h*D - 2*outside
    trace = []
    for p in range(h, -1, -1):
        general = unrestricted_capacity(p, edge_budget, h)
        if general < 2*outside:
            trace.append(Step(p, 0, general, None, None))
            return True, trace

        s = max(0, 2*p-h)
        if s == 0:
            return False, trace
        b = max(0, s-2)
        both = unrestricted_capacity(p, edge_budget-2*b, h)
        edge_cap = edge_budget-b
        one = -1
        if edge_cap >= s:
            ordinary = p*edge_cap-b
            spokes = p*(edge_cap-s) + 2*(D-s)
            one = min(ordinary, spokes) + min(2*h, edge_cap)
        trace.append(Step(p, s, general, both, one))
        if max(both, one) >= 2*outside:
            return False, trace

    raise AssertionError("A zero page cap must either fail or yield the base contradiction.")


def main():
    for a, expected in ((16, 211), (17, 196), (18, 181)):
        first = next(n for n in range(30, expected+1) if replay(n, a)[0])
        assert first == expected
        success, trace = replay(first, a)
        assert success and not replay(first-1, a)[0]
        print(f"a={a} first certified n={first}, 2W={2*(first-29)}")
        for row in trace:
            print(" ", row)
    for n in range(199, 204):
        assert replay(n, 17)[0]
    print("All five orders 199 through 203 pass for a=17.")


if __name__ == "__main__":
    main()
