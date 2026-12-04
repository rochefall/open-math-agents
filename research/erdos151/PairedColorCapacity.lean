import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! Degree accounting for two triangle-free comparison graphs on one residual set. -/
namespace Erdos151.PairedColorCapacity
open Finset

/-- Each core vertex saves a fixed amount plus its loss to deleted vertices. -/
theorem capacity {V : Type*} [DecidableEq V] (U C : Finset V) (sub : C ⊆ U)
    (a b loss : V → ℕ) (limit saving emin : ℕ)
    (ea : 2*emin ≤ ∑ v ∈ U, a v) (eb : 2*emin ≤ ∑ v ∈ U, b v)
    (inside : ∀ v ∈ C, a v + b v + (saving + loss v) ≤ limit)
    (outside : ∀ v ∈ U, v ∉ C → a v + b v ≤ limit) :
    4*emin + (C.card*saving + ∑ v ∈ C, loss v) ≤ U.card*limit := by
  classical
  have p := Finset.sum_le_sum (s := U) (g := fun _ => limit)
    (f := fun v => (a v + b v) + (if v ∈ C then saving + loss v else 0))
    (fun v hv => by
      by_cases h : v ∈ C
      · simpa [h] using inside v h
      · simpa [h] using outside v hv h)
  have eq : U.filter (· ∈ C) = C := by ext v; simp only [mem_filter]; exact ⟨And.right, fun h => ⟨sub h,h⟩⟩
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter, eq, Finset.sum_const, nsmul_eq_mul] at p
  calc
    _ = (2*emin+2*emin)+(C.card*saving+∑ v ∈ C, loss v) := by omega
    _ ≤ ((∑ v ∈ U, a v)+(∑ v ∈ U, b v))+(C.card*saving+∑ v ∈ C, loss v) := by gcongr
    _ ≤ _ := p

/-- The published 40-vertex edge bound and fourteen retained core vertices conflict. -/
theorem order_forty (s : ℕ) (hs : 14 ≤ s) : ¬ (4*161 + s*6 ≤ 40*18) := by omega

/-- Check the loss bound when the deleted vertices are the center and part of its link. -/
theorem restored_cut : ∀ z : Fin 8, 2 ≤ z.val →
    128 < 6*(24-z.val) + (8*z.val-2*(z.val-1)-2*((z.val-2)^2 / 4)) := by decide

end Erdos151.PairedColorCapacity
