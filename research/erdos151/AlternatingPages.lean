import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! Common-remote page exchanges for induced triangle-free sets. -/

namespace Erdos151.AlternatingPages

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [DecidableEq V]

private theorem free_three_iff (G : SimpleGraph V) (U : Finset V) :
    G.CliqueFreeOn (U : Set V) 3 ↔
      ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, G.Adj a b → G.Adj a c → ¬ G.Adj b c := by
  classical
  constructor
  · intro free a ha b hb c hc ab ac bc
    apply free (t := {a,b,c}) ?_ (is3Clique_triple_iff.mpr ⟨ab,ac,bc⟩)
    simp only [coe_insert, coe_singleton, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨ha,hb,hc⟩
  · intro no t inside tri
    obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := is3Clique_iff.mp tri
    exact no a (inside (by simp)) b (inside (by simp)) c (inside (by simp)) ab ac bc

/-- If all cross edges form a matching, arbitrary edges within the two
triangle-free layers cannot create a triangle in their union. -/
theorem free_union_matching (G : SimpleGraph V) (O P : Finset V)
    (old : G.CliqueFreeOn (O : Set V) 3) (pages : G.CliqueFreeOn (P : Set V) 3)
    (oneOld : ∀ p ∈ P, ∀ a ∈ O, ∀ b ∈ O, G.Adj p a → G.Adj p b → a = b)
    (onePage : ∀ a ∈ O, ∀ p ∈ P, ∀ q ∈ P, G.Adj a p → G.Adj a q → p = q) :
    G.CliqueFreeOn ((O ∪ P : Finset V) : Set V) 3 := by
  apply (free_three_iff G _).mpr
  intro a ha b hb c hc ab ac bc
  rcases mem_union.mp ha with ao | ap <;>
    rcases mem_union.mp hb with bo | bp <;>
    rcases mem_union.mp hc with co | cp
  · exact (free_three_iff G _).mp old _ ao _ bo _ co ab ac bc
  · exact ab.ne (oneOld _ cp _ ao _ bo ac.symm bc.symm)
  · exact ac.ne (oneOld _ bp _ ao _ co ab.symm bc)
  · exact bc.ne (onePage _ ao _ bp _ cp ab ac)
  · exact bc.ne (oneOld _ ap _ bo _ co ab ac)
  · exact ac.ne (onePage _ bo _ ap _ cp ab.symm bc)
  · exact ab.ne (onePage _ co _ ap _ bp ac.symm bc.symm)
  · exact (free_three_iff G _).mp pages _ ap _ bp _ cp ab ac bc

/-- The page family may contain arbitrary chords. Its common neighbor z
certifies that it is triangle-free. After deleting D, each page has at
most its own distinct named contact in the surviving old set. -/
theorem common_remote_budget {I : Type*} [Fintype I] (G : SimpleGraph V)
    (four : G.CliqueFree 4) (S D : Finset V) (z : V) (page contact : I ↪ V)
    (old : G.CliqueFreeOn (S : Set V) 3) (k : ℕ)
    (bound : ∀ T : Finset V, G.CliqueFreeOn (T : Set V) 3 → T.card ≤ S.card + k)
    (outside : ∀ i, page i ∉ S) (remote : ∀ i, G.Adj z (page i))
    (neighbors : ∀ i x, x ∈ S → G.Adj (page i) x → x ∈ D ∨ x = contact i) :
    Fintype.card I ≤ D.card + k := by
  classical
  let O := S \ D
  let P := univ.map page
  have os : O ⊆ S := sdiff_subset
  have old' : G.CliqueFreeOn (O : Set V) 3 := CliqueFreeOn.subset G (show (O : Set V) ⊆ S from os) old
  have link : G.CliqueFreeOn (G.neighborSet z) 3 := by
    have all : G.CliqueFreeOn Set.univ (3 + 1) := fun _ _ => four _
    simpa using (CliqueFreeOn.of_succ G all (Set.mem_univ z))
  have psub : (P : Set V) ⊆ G.neighborSet z := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_map.mp ha
    exact remote i
  have contact_eq (i : I) (x : V) (hx : x ∈ O) (adj : G.Adj (page i) x) :
      x = contact i := (neighbors i x (os hx) adj).resolve_left (mem_sdiff.mp hx).2
  have unionfree : G.CliqueFreeOn ((O ∪ P : Finset V) : Set V) 3 := by
    apply free_union_matching G O P old' (CliqueFreeOn.subset G psub link)
    · intro p hp a ha b hb pa pb
      obtain ⟨i,_,rfl⟩ := mem_map.mp hp
      exact (contact_eq i a ha pa).trans (contact_eq i b hb pb).symm
    · intro x hx p hp q hq xp xq
      obtain ⟨i,_,rfl⟩ := mem_map.mp hp
      obtain ⟨j,_,rfl⟩ := mem_map.mp hq
      exact congrArg page (contact.injective ((contact_eq i x hx xp.symm).symm.trans
        (contact_eq j x hx xq.symm)))
  have dis : Disjoint O P := by
    apply Finset.disjoint_left.mpr
    intro p ho hp
    obtain ⟨i,_,rfl⟩ := mem_map.mp hp
    exact outside i (os ho)
  have size := bound _ unionfree
  rw [card_union_of_disjoint dis] at size
  have pcard : P.card = Fintype.card I := by simp [P]
  have cover : S ⊆ O ∪ D := by
    intro x hx
    by_cases hd : x ∈ D
    · exact mem_union_right _ hd
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hd⟩)
  have deleted := (card_le_card cover).trans (card_union_le O D)
  omega

/-- A five-edge path with one common remote for its pages cannot occur
at a maximum triangle-free set. Retain path vertices 0,2,3,5 and add
pages 0,1,3,4 after deleting z and path vertices 1,4. -/
theorem five_edge_path {G : SimpleGraph V} (four : G.CliqueFree 4)
    (S : Finset V) (z : V) (rim : Fin 6 ↪ V) (page : Fin 5 ↪ V)
    (old : G.CliqueFreeOn (S : Set V) 3)
    (outside : ∀ i, page i ∉ S) (remote : ∀ i, G.Adj z (page i))
    (contacts : ∀ i x, x ∈ S → G.Adj (page i) x →
       x=z ∨ x=rim i.castSucc ∨ x=rim i.succ) :
    ∃ T : Finset V, G.CliqueFreeOn (T : Set V) 3 ∧ S.card < T.card := by
  classical
  by_contra! maximum
  let pick : Fin 4 ↪ Fin 5 := ⟨![0,1,3,4], by decide⟩
  let keep : Fin 4 ↪ Fin 6 := ⟨![0,2,3,5], by decide⟩
  let D : Finset V := {z,rim 1,rim 4}
  have locations (i : Fin 4) : ((pick i).castSucc = 1 ∨ (pick i).castSucc = 4 ∨
      (pick i).castSucc = keep i) ∧
      ((pick i).succ = 1 ∨ (pick i).succ = 4 ∨ (pick i).succ = keep i) := by
    fin_cases i <;> decide
  have handle (i : Fin 4) (j : Fin 6) (hj : j=1 ∨ j=4 ∨ j=keep i) :
      rim j ∈ D ∨ rim j = rim (keep i) := by
    rcases hj with rfl | rfl | rfl <;> simp [D]
  have h := common_remote_budget G four S D z (pick.trans page) (keep.trans rim)
    old 0 (by simpa using maximum) (fun i => outside (pick i)) (fun i => remote (pick i))
    (by
      intro i x hx adj
      rcases contacts (pick i) x hx adj with rfl | rfl | rfl
      · exact Or.inl (by simp [D])
      · exact handle i _ (locations i).1
      · exact handle i _ (locations i).2)
  have cardD : D.card ≤ 3 := by
    dsimp [D]
    calc
      _ ≤ ({rim 1,rim 4} : Finset V).card + 1 := card_insert_le _ _
      _ ≤ (({rim 4} : Finset V).card + 1) + 1 := Nat.add_le_add_right (card_insert_le _ _) _
      _ = 3 := by simp
  simp only [Fintype.card_fin, Nat.add_zero] at h
  omega

#print axioms common_remote_budget
#print axioms five_edge_path

end Erdos151.AlternatingPages
