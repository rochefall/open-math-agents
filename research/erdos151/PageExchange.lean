import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.Hall.Finite

/-! General neighborhood exchanges for maximum complements of clique transversals. -/

open Finset SimpleGraph
open scoped Classical

namespace Erdos151.PageExchange

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An outside neighbor of v can be charged either to v itself, if v is in S,
or to an S-vertex finishing an induced two-edge path from v. -/
noncomputable def options (G : SimpleGraph V) (S : Finset V) (v x : V) : Finset V :=
  S.filter fun y => y = v ∨ (¬ G.Adj v y ∧ G.Adj x y)

/-- All neighbors selected in A can be inserted together after deleting their options. -/
theorem exchange (G : SimpleGraph V) (S A : Finset V) (v : V)
    (free : G.IsCliqueTransversal Sᶜ)
    (near : ∀ a ∈ A, G.Adj v a ∧ a ∉ S) :
    G.IsCliqueTransversal ((S \ A.biUnion (options G S v)) ∪ A)ᶜ := by
  classical
  intro K hK
  by_contra no
  have subset (x : V) (hx : x ∈ K) : x ∈ (S \ A.biUnion (options G S v)) ∪ A := by
    by_contra outside
    exact no ⟨x, hx, mem_compl.mpr outside⟩
  obtain ⟨a, haK, haS⟩ := free K hK
  have ha : a ∈ A := (mem_union.mp (subset a haK)).resolve_left fun h =>
    (mem_compl.mp haS) (mem_sdiff.mp h).1
  have inside (x : V) (hx : x ∈ K) : G.Adj v x := by
    rcases mem_union.mp (subset x hx) with old | new
    · obtain ⟨hxS, hxdel⟩ := mem_sdiff.mp old
      by_contra hxv
      apply hxdel
      apply mem_biUnion.mpr ⟨a, ha, ?_⟩
      apply mem_filter.mpr ⟨hxS, ?_⟩
      right
      refine ⟨hxv, hK.1.1 haK hx ?_⟩
      intro h
      exact (near a ha).2 (h ▸ hxS)
    · exact (near x new).1
  have enlarged : G.IsClique ((insert v K : Finset V) : Set V) := by
    rw [coe_insert]
    exact hK.1.1.insert fun x hx _ => inside x hx
  have back := hK.1.2 enlarged (subset_insert v K)
  exact G.loopless.irrefl v (inside v (back (mem_insert_self v K)))

/-- For a maximum free S, every neighborhood exchange obeys the Hall inequalities. -/
theorem hall (G : SimpleGraph V) (S A : Finset V) (v : V)
    (free : G.IsCliqueTransversal Sᶜ)
    (maximum : ∀ T : Finset V, G.IsCliqueTransversal Tᶜ → T.card ≤ S.card)
    (near : ∀ a ∈ A, G.Adj v a ∧ a ∉ S) :
    A.card ≤ (A.biUnion (options G S v)).card := by
  classical
  let B := A.biUnion (options G S v)
  have sub : B ⊆ S := by
    intro x hx
    obtain ⟨a, _, hx⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hx).1
  have apart : Disjoint (S \ B) A := by
    apply Finset.disjoint_left.mpr
    intro x ha hb
    exact (near x hb).2 (mem_sdiff.mp ha).1
  have h := maximum _ (exchange G S A v free near)
  change ((S \ B) ∪ A).card ≤ S.card at h
  rw [card_union_of_disjoint apart] at h
  have count := card_sdiff_add_card_eq_card sub
  change A.card ≤ B.card
  omega

/-- Distinct representatives in S for all outside neighbors. At most one can be v.
Every other representative is a nonneighbor of v adjacent to its assigned neighbor. -/
theorem matching (G : SimpleGraph V) (S : Finset V) (v : V)
    (free : G.IsCliqueTransversal Sᶜ)
    (maximum : ∀ T : Finset V, G.IsCliqueTransversal Tᶜ → T.card ≤ S.card) :
    ∃ f : {x : V // G.Adj v x ∧ x ∉ S} → V, Function.Injective f ∧
      ∀ x, f x ∈ S ∧ (f x = v ∨ (¬ G.Adj v (f x) ∧ G.Adj x.val (f x))) := by
  classical
  let D := {x : V // G.Adj v x ∧ x ∉ S}
  let opts (x : D) := options G S v x.val
  have marriage (U : Finset D) : U.card ≤ (U.biUnion opts).card := by
    let A := U.map (Function.Embedding.subtype _)
    have near (a : V) (ha : a ∈ A) : G.Adj v a ∧ a ∉ S := by
      obtain ⟨x, _, rfl⟩ := mem_map.mp ha
      exact x.property
    have hh := hall G S A v free maximum near
    have same : A.biUnion (options G S v) = U.biUnion opts := by
      ext y
      constructor
      · intro hy
        obtain ⟨a, ha, hy⟩ := mem_biUnion.mp hy
        obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
        exact mem_biUnion.mpr ⟨x,hx,hy⟩
      · intro hy
        obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hy
        exact mem_biUnion.mpr ⟨x.val,mem_map.mpr ⟨x,hx,rfl⟩,hy⟩
    simpa only [A, card_map, same] using hh
  obtain ⟨f, inj, pick⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' opts).mp marriage
  exact ⟨f, inj, fun x => mem_filter.mp (pick x)⟩

/-- At most one outside neighbor has all its S-neighbors inside the closed
neighborhood of v. This is the one-for-two obstruction used for clean pages. -/
theorem unique_closed_neighbor (G : SimpleGraph V) (S : Finset V) (v a b : V)
    (free : G.IsCliqueTransversal Sᶜ)
    (maximum : ∀ T : Finset V, G.IsCliqueTransversal Tᶜ → T.card ≤ S.card)
    (ha : G.Adj v a ∧ a ∉ S) (hb : G.Adj v b ∧ b ∉ S)
    (closea : ∀ y ∈ S, G.Adj a y → y = v ∨ G.Adj v y)
    (closeb : ∀ y ∈ S, G.Adj b y → y = v ∨ G.Adj v y) : a = b := by
  classical
  obtain ⟨f, inj, pick⟩ := matching G S v free maximum
  have forced (x : {x : V // G.Adj v x ∧ x ∉ S})
      (close : ∀ y ∈ S, G.Adj x.val y → y = v ∨ G.Adj v y) : f x = v := by
    obtain ⟨inside, self | ⟨far, adj⟩⟩ := pick x
    · exact self
    · exact (close (f x) inside adj).resolve_right far
  exact congrArg Subtype.val (inj ((forced ⟨a,ha⟩ closea).trans (forced ⟨b,hb⟩ closeb).symm))

/-- Two alternatives that fail to be adjacent can be inserted simultaneously. -/
theorem nonadjacent_insertions (G : SimpleGraph V) (T : Finset V) (a b : V)
    (apart : ¬ G.Adj a b) (ha : G.IsCliqueTransversal (insert a T)ᶜ)
    (hb : G.IsCliqueTransversal (insert b T)ᶜ) :
    G.IsCliqueTransversal (insert a (insert b T))ᶜ := by
  classical
  intro K hK
  by_contra no
  have sub (x : V) (hx : x ∈ K) : x ∈ insert a (insert b T) := by
    by_contra outside
    exact no ⟨x,hx,mem_compl.mpr outside⟩
  obtain ⟨x, hx, off⟩ := hb K hK
  have xa : x = a := (mem_insert.mp (sub x hx)).resolve_right (mem_compl.mp off)
  obtain ⟨y, hy, beyond⟩ := ha K hK
  have yb : y = b := by
    rcases mem_insert.mp (sub y hy) with ya | iy
    · exact False.elim ((mem_compl.mp beyond) (mem_insert.mpr (Or.inl ya)))
    · exact (mem_insert.mp iy).resolve_right fun yt =>
        (mem_compl.mp beyond) (mem_insert.mpr (Or.inr yt))
  subst x
  subst y
  have ne : a ≠ b := fun eq => (mem_compl.mp off) (mem_insert.mpr (Or.inl eq))
  exact apart (hK.1.1 hx hy ne)

/-- Adjacent-to-each-other substitutes for a removed vertex: any two distinct
outside vertices that can individually replace s must be adjacent. -/
theorem substitutes_adjacent (G : SimpleGraph V) (S : Finset V) (s a b : V)
    (hs : s ∈ S) (ha : a ∉ S) (hb : b ∉ S) (ne : a ≠ b)
    (maximum : ∀ T : Finset V, G.IsCliqueTransversal Tᶜ → T.card ≤ S.card)
    (swa : G.IsCliqueTransversal (insert a (S.erase s))ᶜ)
    (swb : G.IsCliqueTransversal (insert b (S.erase s))ᶜ) : G.Adj a b := by
  classical
  by_contra gap
  have bound := maximum _ (nonadjacent_insertions G _ _ _ gap swa swb)
  have na : a ∉ insert b (S.erase s) := fun h =>
    (mem_insert.mp h).elim ne (fun h => ha (mem_of_mem_erase h))
  have nb : b ∉ S.erase s := fun h => hb (mem_of_mem_erase h)
  rw [card_insert_of_notMem na, card_insert_of_notMem nb, card_erase_of_mem hs] at bound
  have pos := card_pos.mpr ⟨s, hs⟩
  omega

#print axioms substitutes_adjacent
#print axioms matching
#print axioms unique_closed_neighbor

end Erdos151.PageExchange
