import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic

/-! The fiber argument and the zero-sum matched-neighbor correction. -/
namespace Erdos151.CoreFiberBalance
open Finset
variable {V : Type*}

/-- The union of two independent sets in a simple graph contains no triangle. -/
theorem two_fibers {G : SimpleGraph V} {A B : Set V}
    (a : ∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y)
    (b : ∀ x ∈ B, ∀ y ∈ B, ¬G.Adj x y)
    {x y z : V} (hx : x ∈ A ∪ B) (hy : y ∈ A ∪ B) (hz : z ∈ A ∪ B)
    (xy : G.Adj x y) (xz : G.Adj x z) : ¬G.Adj y z := by
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz
  all_goals first
    | exact (a _ hx _ hy xy).elim
    | exact (b _ hx _ hy xy).elim
    | exact (a _ hx _ hz xz).elim
    | exact (b _ hx _ hz xz).elim
    | exact a _ hy _ hz
    | exact b _ hy _ hz

/-- When w is the indicator of matched vertices, J excludes the mate of v. -/
theorem matched_neighbor_balance [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℤ) :
    (∑ v : V, ((∑ u ∈ G.neighborFinset v, w u) - w v -
      w v * ((G.degree v : ℤ) - 1))) = 0 := by
  classical
  have swap : (∑ v : V, ∑ u ∈ G.neighborFinset v, w u) =
      ∑ u : V, (G.degree u : ℤ) * w u := by
    calc
      _ = ∑ v : V, ∑ u : V, if G.Adj v u then w u else 0 := by
        simp only [G.neighborFinset_eq_filter, Finset.sum_filter]
      _ = ∑ u : V, ∑ v : V, if G.Adj v u then w u else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro u _
        calc
          _ = ∑ v : V, if G.Adj u v then w u else 0 := by
            apply Finset.sum_congr rfl
            intro v _
            by_cases h : G.Adj v u
            · simp [h, h.symm]
            · have hh : ¬G.Adj u v := fun huv => h huv.symm
              simp [h, hh]
          _ = ∑ _v ∈ G.neighborFinset u, w u := by
            simp only [G.neighborFinset_eq_filter, Finset.sum_filter]
          _ = _ := by simp [G.card_neighborFinset_eq_degree]
  calc
    _ = ∑ v : V, ((∑ u ∈ G.neighborFinset v, w u) - (G.degree v : ℤ) * w v) := by
        apply Finset.sum_congr rfl
        intro v _
        ring
    _ = 0 := by rw [Finset.sum_sub_distrib, swap, sub_self]

end Erdos151.CoreFiberBalance
