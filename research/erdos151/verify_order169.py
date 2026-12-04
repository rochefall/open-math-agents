"""Exact pure-priority certificate at order 169, using the published local cuts."""
from fractions import Fraction
from pathlib import Path
import sys

# In the research bundle these companion modules are placed beside this file.
if not Path(__file__).with_name('verify_conditioned_links.py').exists():
    sys.path.insert(0, str(Path(__file__).resolve().parents[3] / 'outputs'))
from verify_conditioned_links import (balanced_pairs, choose, conditioned_weight, counts,
                                      deletion_choices, maximum_pairs, priority_weights)
from verify_mixed_pair_pressure import basic_scalar, scalar
from verify_proper_contact import verify as verify_proper


def verify_maximum():
    n, m, book = 169, 26, 16
    outside = n-m-1
    den, weights = priority_weights(m)
    most_edges = (m*m-4*outside)//2
    worst = None
    number = refined = 0
    for e in range(most_edges, -1, -1):
        ordinary = counts(m, e, book)
        if ordinary is None:
            continue
        raw = sum(a*b for a,b in zip(ordinary,weights))
        possibilities = []
        for x in range(m*m-4*outside-2*e+1):
            K = m*m-4*outside-2*e-x
            U = min(e, m, (m+4*K)//2)
            J = max(2*outside-U, basic_scalar(m,outside,e,K), scalar(m,outside,e,K))
            possibilities.append((8*x-J,x,J))
        extra, x, J = max(possibilities)
        for M in range(balanced_pairs(m,2*e), maximum_pairs(m,2*e,book)+1):
            target = 50*m + extra + M
            triples = choose(m,3) - (m-2)*e + M
            score = raw + weights[3]*max(0,triples-ordinary[3])
            if 50*n*score <= target*den:
                refined += 1
                conditioned = conditioned_weight(m,m,e,book,M)
                if conditioned is None:
                    continue
                score = max(score,conditioned)
            margin = Fraction(50*n*score-target*den,50*den)
            assert margin > 0, (e,M,x,J,margin)
            row = (margin,m,e,M,x,J)
            worst = min(row,worst) if worst else row
            number += 1
    conditioned_weight.cache_clear()
    deletion_choices.cache_clear()
    print('169 maximum links:',number,'rows,',refined,'refined, minimum',worst,flush=True)
    return number, worst


if __name__ == '__main__':
    proper = verify_proper(169,26,16)
    assert proper == (56908, (Fraction(1189,2523675),24,48,609,0,192))
    maximum = verify_maximum()
    assert maximum == (9839, (Fraction(19,9450),26,53,228,0,331))
