import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Arithmetic certificates for the finite triangle-free-set comparison.
The entries of witnessOrder are supplied Ramsey constructions. -/

namespace Erdos151.ExchangeArithmetic

/-- Values are indexed by the maximum allowable independence number. -/
def witnessOrder (m : Fin 26) : ℤ :=
  [0,2,5,8,13,16,21,26,35,38,45,48,57,63,72,78,91,97,105,110,
   121,130,136,150,159,162][m.val]!

/-- With n vertices, maximum triangle-free induced set of order m and
maximum degree d, j indicates that the chosen set is a full neighborhood.
The low-degree incidence inequality uses the fifth-contact refinement. -/
def admissible (n m d j : ℤ) : Prop :=
  let L := m*d - 4*(n-m) - j*(m-4)
  let P := ((d+1)*m-n) / d
  0 ≤ L ∧ j ≤ P ∧ 2*(n-m-m/2-j) ≤ L*(P-j+1)

instance (n m d j : ℤ) : Decidable (admissible n m d j) := by
  unfold admissible
  infer_instance

/-- Eliminate the number h of nonclean bases and the number U of other low
vertices from the structural count. All inequalities use exact integers. -/
theorem eliminate_counts (n m d j h U : ℤ) 
    (h0 : 0 ≤ h) (P0 : j ≤ ((d+1)*m-n)/d)
    (budget : h ≤ m*d-4*(n-m)-j*(m-4))
    (count : 2*(n-m-m/2-j) ≤ 2*U + (m*d-4*(n-m)-j*(m-4)-h))
    (pages : 2*U ≤ h*(((d+1)*m-n)/d-j+1)) :
    admissible n m d j := by
  refine ⟨h0.trans budget, P0, ?_⟩
  let L := m*d-4*(n-m)-j*(m-4)
  let P := ((d+1)*m-n)/d
  have gain : 0 ≤ (L-h)*(P-j) :=
    mul_nonneg (sub_nonneg.mpr budget) (sub_nonneg.mpr P0)
  change 2*(n-m-m/2-j) ≤ L*(P-j+1)
  change 2*(n-m-m/2-j) ≤ 2*U+(L-h) at count
  change 2*U ≤ h*(P-j+1) at pages
  nlinarith

/-- At the first order exceeding the witness for m, neither degree case
can satisfy the relaxed necessary constraints. When one bare-edge center
has been removed, test the smaller region at the witness order itself. -/
theorem checked_ranges :
    ∀ m : Fin 26, 4 ≤ m.val → m.val ≤ 24 →
      let M : ℤ := m.val
      let n := witnessOrder m + 1
      (¬ admissible n M M 1 ∧ ¬ admissible n M (M-1) 0) ∧
      (m.val ≤ 23 →
        ¬ admissible (n-1) M M 1 ∧ ¬ admissible (n-1) M (M-1) 0) := by
  decide

/-- With the bare edges forming a matching, m ≤ 17 is excluded by the
refined degree count and the two additional witness orders. -/
theorem matching_range : ∀ m : Fin 26, 1 ≤ m.val → m.val ≤ 17 →
    let M : ℤ := m.val
    let w : ℤ := if m.val = 15 then 81 else if m.val = 17 then 99 else witnessOrder m
    M^2 + 6*M + 4 < 4*(w+1) := by
  decide

end Erdos151.ExchangeArithmetic
