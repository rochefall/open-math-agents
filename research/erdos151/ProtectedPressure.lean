import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Push

/-! Edge saturation with a prescribed family of edges that must remain bare. -/

namespace Erdos151.ProtectedPressure
open SimpleGraph Finset
variable {V : Type*}

/-- The protected edges have no common neighbor in the host. -/
def StaysBare (F H : SimpleGraph V) : Prop :=
  ∀ ⦃a b z : V⦄, F.Adj a b → H.Adj a z → ¬ H.Adj b z

private theorem triangle_after_adding {F H : SimpleGraph V} {x y : V}
    (hn : x≠y) (holds : StaysBare F H) (fails : ¬StaysBare F (H ⊔ edge x y)) :
    (∃ z, F.Adj x z ∧ H.Adj y z) ∨ (∃ z, F.Adj y z ∧ H.Adj x z) := by
  classical
  unfold StaysBare at fails
  push Not at fails
  obtain ⟨a,b,z,hab,haz,hbz⟩ := fails
  have one {a b z : V} (hold : F.Adj a b) (fresh : (edge x y).Adj a z) (old : H.Adj b z) :
      (∃ w, F.Adj x w ∧ H.Adj y w) ∨ (∃ w, F.Adj y w ∧ H.Adj x w) := by
    rcases (edge_adj _ _ _ _).mp fresh with ⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,_⟩
    · exact Or.inl ⟨_, hold,old.symm⟩
    · exact Or.inr ⟨_, hold,old.symm⟩
  rcases haz with ha | ha <;> rcases hbz with hb | hb
  · exact (holds hab ha hb).elim
  · exact one hab.symm hb ha
  · exact one hab ha hb
  · have hne := hab.ne
    simp only [edge_adj] at ha hb
    grind

private theorem clique_after_adding {H : SimpleGraph V} {x y : V} (hf : H.CliqueFree 4)
    (hn : x≠y) (fails : ¬ (H ⊔ edge x y).CliqueFree 4) :
    ∃ a b, H.Adj a b ∧ H.Adj x a ∧ H.Adj x b ∧ H.Adj y a ∧ H.Adj y b := by
  classical
  obtain ⟨t,hc⟩ := not_forall_not.1 fails
  have p := hf.mem_of_sup_edge_isNClique hc
  have q := hf.mem_of_sup_edge_isNClique (edge_comm .. ▸ hc)
  let s := (t.erase x).erase y
  have hx : x∉s := by simp [s]
  have hy : y∉s := by simp [s]
  have left : H.IsNClique 3 (insert x s) := by
    dsimp [s]
    rw [erase_right_comm, insert_erase (mem_erase_of_ne_of_mem hn p)]
    exact (edge_comm .. ▸ hc).erase_of_sup_edge_of_mem q
  have right : H.IsNClique 3 (insert y s) := by
    dsimp [s]
    rw [insert_erase (mem_erase_of_ne_of_mem hn.symm q)]
    exact hc.erase_of_sup_edge_of_mem p
  have sc : s.card=2 := by have hh:=left.2; rw [card_insert_of_notMem hx] at hh; omega
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp sc
  have ha : a∈s := by simp [eq]
  have hb : b∈s := by simp [eq]
  exact ⟨a,b,left.1 (mem_insert_of_mem ha) (mem_insert_of_mem hb) ab,
    left.1 (mem_insert_self ..) (mem_insert_of_mem ha) (fun h => hx (h ▸ ha)),
    left.1 (mem_insert_self ..) (mem_insert_of_mem hb) (fun h => hx (h ▸ hb)),
    right.1 (mem_insert_self ..) (mem_insert_of_mem ha) (fun h => hy (h ▸ ha)),
    right.1 (mem_insert_self ..) (mem_insert_of_mem hb) (fun h => hy (h ▸ hb))⟩

/-- Every failed insertion is blocked by a K₄, a protected edge at x, or a
protected edge at y. The maximal host is spanning and keeps F bare. -/
theorem exists_protected_saturation [Finite V] (F G : SimpleGraph V)
    (below : F≤G) (hf : G.CliqueFree 4) (hb : StaysBare F G) :
    ∃ H : SimpleGraph V, G≤H ∧ F≤H ∧ H.CliqueFree 4 ∧ StaysBare F H ∧
      ∀ x y : V, x≠y → ¬H.Adj x y →
        (∃ a b, H.Adj a b ∧ H.Adj x a ∧ H.Adj x b ∧ H.Adj y a ∧ H.Adj y b) ∨
        (∃ z, F.Adj x z ∧ H.Adj y z) ∨ (∃ z, F.Adj y z ∧ H.Adj x z) := by
  classical
  let P (K : SimpleGraph V) := K.CliqueFree 4 ∧ StaysBare F K
  have pG : P G := ⟨hf,hb⟩
  obtain ⟨H,gh,maximal⟩ := @Finite.exists_le_maximal _ _ _ P G pG
  refine ⟨H,gh,below.trans gh,maximal.1.1,maximal.1.2,?_⟩
  intro x y hn hna
  have fail := maximal.not_prop_of_gt (H.lt_sup_edge x y hn hna)
  by_cases hclique : (H ⊔ edge x y).CliqueFree 4
  · exact Or.inr (triangle_after_adding hn maximal.1.2 (fun h => fail ⟨hclique,h⟩))
  · exact Or.inl (clique_after_adding maximal.1.1 hn hclique)

end Erdos151.ProtectedPressure
