import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic

/-! Degree and spoke lemmas for the Ramsey-jump and three-deletion arguments. -/

namespace Erdos151.RamseyJump

open Finset
open SimpleGraph

/-- An independent set in the nonneighbors of v can be enlarged by v.
A Ramsey bound on every large induced region therefore forces minimum degree. -/
theorem degree_floor {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (m R : ℕ)
    (upper : ∀ I : Finset V, B.IsIndepSet (I : Set V) → I.card ≤ m)
    (ramsey : ∀ S : Finset V, R ≤ S.card → ∃ I : Finset V, I ⊆ S ∧
      B.IsIndepSet (I : Set V) ∧ m ≤ I.card)
    (v : V) : Fintype.card V ≤ R + B.degree v := by
  classical
  let N := B.neighborFinset v
  have vn : v ∉ N := by simp [N]
  let S := (insert v N)ᶜ
  have bound : S.card < R := by
    by_contra! hs
    obtain ⟨I, sub, ind, sz⟩ := ramsey S hs
    have sep (z : V) (hz : z ∈ I) : z ≠ v ∧ ¬ B.Adj v z := by
      have hz' := sub hz
      simpa [S, N, not_or] using hz'
    have vi : v ∉ I := fun h => (sep v h).1 rfl
    have ins : B.IsIndepSet (↑(insert v I) : Set V) := by
      rw [Finset.coe_insert, SimpleGraph.isIndepSet_iff]
      exact (B.isIndepSet_iff.mp ind).insert
        (fun z hz _ => ⟨(sep z hz).2, fun e => (sep z hz).2 e.symm⟩)
    have h := upper (insert v I) ins
    rw [Finset.card_insert_of_notMem vi] at h
    omega
  have split := Finset.card_add_card_compl (insert v N)
  rw [Finset.card_insert_of_notMem vn] at split
  change N.card + 1 + S.card = Fintype.card V at split
  have deg : N.card = B.degree v := B.card_neighborFinset_eq_degree v
  omega

/-- With the missing rim edge labelled 01, one may color its endpoints
alike and the complementary pair oppositely to the color of edge 23. -/
theorem four_spokes (L : SimpleGraph (Fin 4)) (missing : ¬ L.Adj 0 1)
    (rim : Fin 4 → Fin 4 → Bool) (symm : ∀ i j, rim i j = rim j i) :
    ∃ f : Fin 4 → Bool, ∀ i j, L.Adj i j → f i = f j → f i ≠ rim i j := by
  let c := rim 2 3
  refine ⟨fun i => if i < 2 then c else !c, ?_⟩
  intro i j ij h
  have rev : ¬ L.Adj 1 0 := fun a => missing a.symm
  have other := symm 3 2
  have ne := ij.ne
  fin_cases i <;> fin_cases j <;> cases hc : rim 2 3 <;> simp_all [c]

end Erdos151.RamseyJump
