"""Assemble a self-contained Lean replay of the all-orders sparse bare-edge theorem."""

import argparse
import hashlib
import sys
from pathlib import Path

PREFIX = "Erdos151.erdos_151.variants.cliqueFree_four"
COMMIT = "fc73e42dabf8cba661cbd40a28b141e14c078953"
INPUTS = (
    (f"{PREFIX}.R2.H1.lean", "57f2005356106054b4f6b259fe8c2eed9ec213a1"),
    (f"{PREFIX}.R2.H2.R3.H1.lean", "960a78765d6fb0f42a846c71127db7115e59e0b6"),
)

THEOREM = """
/-- The clique-transversal bound holds at every order when an independent set
is within two of the Ramsey threshold and the number of bare edges satisfies
the indicated allowance. -/
theorem Erdos151.SparseBareComparison.all_orders {n : ℕ} (G : SimpleGraph (Fin n))
    (four : G.CliqueFree 4) (near : Erdos151.H n ≤ G.indepNum + 2)
    (edges : (Erdos151.SparseBareComparison.bareGraph G).edgeFinset.card
      ≤ n + 3 + 8*((n-32)/52)) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  by_cases low : Erdos151.H n ≤ 9
  · by_cases small : n ≤ 25
    · exact Erdos151Research.bound_at_most_eight
        (Erdos151Research.SmallThresholds.at_most_eight small) G four
    · exact Erdos151Research.bound_at_most_nine (by omega) low G four
  · have order := Erdos151RamseyQuarter.bound n (by omega)
    exact Erdos151.SparseBareComparison.sparse_ramsey_bound G four
      (Erdos151RamseyQuarter.bound_of_order n (by omega)) near edges (by omega)

#print axioms Erdos151.SparseBareComparison.all_orders
"""


def checked_source(repo, name, expected):
    body = (repo / "proofs" / name).read_bytes()
    header = f"blob {len(body)}\0".encode()
    if hashlib.sha1(header + body).hexdigest() != expected:
        raise ValueError(f"Upstream proof has a different Git blob ID: {name}")
    original = body.decode()
    helpers, separator, _ = original.partition("theorem OMA.solution :")
    if not separator:
        raise ValueError(f"Proof entry point missing in {name}")
    lines = [line for line in helpers.splitlines() if not line.startswith("import ")]
    credit = f"-- Source: https://github.com/lefttosolve2/open-math-agents/blob/{COMMIT}/proofs/{name} (via LTS Wiki)"
    return credit + "\n" + "\n".join(lines).replace("/-!", "/-") + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path, help="LTS checkout with the two indexed proofs")
    parser.add_argument("--output", type=Path, help="destination Lean file (default: standard output)")
    args = parser.parse_args()
    comparison = Path(__file__).with_name("SparseBareComparison.lean").read_text()
    blocks = [comparison]
    blocks.extend(checked_source(args.repo, name, digest) for name, digest in INPUTS)
    blocks.append(THEOREM)
    source = "\n".join(blocks)
    if args.output:
        args.output.write_text(source)
    else:
        sys.stdout.write(source)


if __name__ == "__main__":
    main()
