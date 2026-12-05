import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Tactic

/-! Exchange restrictions on the bare neighbors of an independent set in Erdős 151. -/

namespace Erdos151.BareBookMatching

open Finset SimpleGraph
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f29c9f5d6c9a47b6d440eb78150d0b1fcf526ecd/proofs/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R1.H1.lean#L14-L15 (via LTS Wiki)
def Lone {V : Type*} (G : SimpleGraph V) (x y : V) : Prop :=
  G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f29c9f5d6c9a47b6d440eb78150d0b1fcf526ecd/reductions/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R3.H3.R1.lean#L114-L152 (via LTS Wiki)
private theorem free_pair {n : ℕ} (G : SimpleGraph (Fin n)) (S T : Finset (Fin n))
    (hs : G.IsIndepSet (S : Set (Fin n))) (ht : G.IsIndepSet (T : Set (Fin n)))
    (hedge : ∀ a ∈ S, ∀ b ∈ T, G.Adj a b → ∃ z, G.Adj a z ∧ G.Adj b z) :
    G.cliqueTransversalNumber ≤ n - (S ∪ T).card := by
  classical
  have cover : G.IsCliqueTransversal (S ∪ T)ᶜ := by
    intro K hK
    by_contra! bad
    have inside {w} (hw : w ∈ K) : w ∈ S ∨ w ∈ T :=
      mem_union.mp (by simpa only [mem_compl, not_not] using bad w hw)
    obtain ⟨maximal, size⟩ := hK
    have within (D : Finset (Fin n)) (ind : G.IsIndepSet (D : Set (Fin n)))
        {a b : Fin n} (ha : a ∈ K) (hb : b ∈ K) (had : a ∈ D) (hbd : b ∈ D) : a = b := by
      by_contra ne
      exact (ind had hbd ne) (maximal.prop ha hb ne)
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp size
    have ends : ∃ a ∈ K, ∃ b ∈ K, a ∈ S ∧ b ∈ T ∧ G.Adj a b := by
      rcases inside hx with xs | xt <;> rcases inside hy with ys | yt
      · exact False.elim (hxy (within S hs hx hy xs ys))
      · exact ⟨x, hx, y, hy, xs, yt, maximal.prop hx hy hxy⟩
      · exact ⟨y, hy, x, hx, ys, xt, maximal.prop hy hx hxy.symm⟩
      · exact False.elim (hxy (within T ht hx hy xt yt))
    obtain ⟨a, ha, b, hb, has, hbt, hab⟩ := ends
    have only_two {w} (hw : w ∈ K) : w = a ∨ w = b :=
      (inside hw).imp (within S hs hw ha · has) (within T ht hw hb · hbt)
    obtain ⟨z, haz, hbz⟩ := hedge a has b hbt hab
    have hcl : G.IsClique (↑(insert z K) : Set (Fin n)) := by
      rw [coe_insert, isClique_insert]
      refine ⟨maximal.prop, ?_⟩
      intro w hw _
      rcases only_two hw with rfl | rfl
      · exact haz.symm
      · exact hbz.symm
    have hzK := (maximal.le_of_ge hcl (subset_insert z K)) (mem_insert_self z K)
    rcases only_two hzK with rfl | rfl
    · exact G.irrefl haz
    · exact G.irrefl hbz
  have hτ : G.cliqueTransversalNumber ≤ ((S ∪ T)ᶜ).card := Nat.sInf_le ⟨_, cover, rfl⟩
  simpa only [card_compl, Fintype.card_fin] using hτ

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f29c9f5d6c9a47b6d440eb78150d0b1fcf526ecd/reductions/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H1.R1.H3.R1.lean#L1379-L1385 (via LTS Wiki)
private lemma full_nbhd_disj_lone {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (S L : Finset (Fin n))
    (hS : ∀ u ∈ S, G.Adj v u)
    (hL : ∀ w ∈ L, G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w) :
    (∀ w ∈ L, ∀ u ∈ S, ¬ G.Adj w u) ∧ (∀ w1 ∈ L, ∀ w2 ∈ L, ¬ G.Adj w1 w2) := by
  refine ⟨fun w hw u hu hwu => (hL w hw).2 ⟨u, (hS u hu).symm, hwu.symm⟩,
    fun w1 hw1 w2 hw2 h12 => (hL w1 hw1).2 ⟨w2, (hL w2 hw2).1.symm, h12.symm⟩⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f29c9f5d6c9a47b6d440eb78150d0b1fcf526ecd/reductions/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R3.H3.R1.lean#L23-L28 (via LTS Wiki)
private def hallStatement : Prop :=
  ∀ (n d : ℕ) (A B : Finset (Fin n)) (N : Fin n → Finset (Fin n)),
    (∀ a ∈ A, N a ⊆ B) →
    (∀ S ⊆ A, S.card ≤ (S.biUnion N).card + d) →
    ∃ (M : Finset (Fin n)) (f : Fin n → Fin n),
      M ⊆ A ∧ A.card ≤ M.card + d ∧ Set.InjOn f (M : Set (Fin n)) ∧ ∀ a ∈ M, f a ∈ N a

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f29c9f5d6c9a47b6d440eb78150d0b1fcf526ecd/reductions/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R3.H3.R1.lean#L51-L109 (via LTS Wiki)
private theorem hall_with_defect : hallStatement := by
  classical
  intro n d A B N _ hdef
  let e : A ↪ Fin n := Function.Embedding.subtype _
  let expanded (a : A) : Finset (Fin n ⊕ Fin d) := (N a.val).disjSum univ
  have full (S : Finset A) : S.card ≤ (S.biUnion expanded).card := by
    by_cases hempty : S = ∅
    · simp [hempty]
    obtain ⟨a₀, ha₀⟩ := nonempty_iff_ne_empty.mpr hempty
    let T := S.map e
    have hT : T ⊆ A := by
      intro v hv
      obtain ⟨a, _, rfl⟩ := mem_map.mp hv
      exact a.property
    have heq : S.biUnion expanded = (T.biUnion N).disjSum (univ : Finset (Fin d)) := by
      ext u
      rcases u with p | q
      · simp only [mem_biUnion, expanded, inl_mem_disjSum]
        constructor
        · rintro ⟨a, ha, hp⟩
          exact ⟨a.val, mem_map.mpr ⟨a, ha, rfl⟩, hp⟩
        · rintro ⟨v, hv, hp⟩
          obtain ⟨a, ha, rfl⟩ := mem_map.mp hv
          exact ⟨a, ha, hp⟩
      · simp only [mem_biUnion, expanded, inr_mem_disjSum, mem_univ, and_true, iff_true]
        exact ⟨a₀, ha₀⟩
    rw [heq, card_disjSum, card_univ, Fintype.card_fin]
    simpa [T] using hdef T hT
  obtain ⟨g, hg, permitted⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective expanded).mp full
  let C : Finset A := univ.filter (fun a => ∃ p : Fin n, g a = Sum.inl p)
  let f (v : Fin n) := if hv : v ∈ A then (g ⟨v, hv⟩).elim id (fun _ => v) else v
  have picked (a : A) (ha : a ∈ C) : g a = Sum.inl (f a.val) := by
    obtain ⟨p, hp⟩ := (mem_filter.mp ha).2
    simp [f, a.property, hp]
  have dummy : Cᶜ.image g ⊆ (univ : Finset (Fin d)).image Sum.inr := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    cases h : g a with
    | inl p => exact False.elim ((mem_compl.mp ha) (mem_filter.mpr ⟨mem_univ _, p, h⟩))
    | inr q => exact mem_image.mpr ⟨q, mem_univ _, rfl⟩
  have dummyBound := card_le_card dummy
  rw [card_image_of_injective _ hg, card_image_of_injective _ Sum.inr_injective,
    card_compl, card_univ, Fintype.card_fin, Fintype.card_coe] at dummyBound
  have size : A.card ≤ (C.map e).card + d := by
    rw [card_map]
    omega
  refine ⟨C.map e, f, ?_, size, ?_, ?_⟩
  · intro v hv
    obtain ⟨a, _, rfl⟩ := mem_map.mp hv
    exact a.property
  · intro v hv w hw heq
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hv
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hw
    exact congrArg e (hg ((picked a ha).trans ((congrArg Sum.inl heq).trans (picked b hb).symm)))
  · intro v hv
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hv
    have h := permitted a
    rw [picked a ha] at h
    exact inl_mem_disjSum.mp h

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- The bare neighbors of an outside vertex in the chosen independent set. -/
noncomputable def bareSupport (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) (x : Fin n) :=
  I.filter (Lone G x)

/-- Outside vertices having this exact set of bare neighbors in I. -/
noncomputable def supportClass (G : SimpleGraph (Fin n)) (I A : Finset (Fin n)) :=
  Iᶜ.filter (fun x => bareSupport G I x = A)

/-- Removing a set that meets every crossing bare edge permits an independent exchange. -/
theorem exchange_count {I X B : Finset (Fin n)} (hI : G.IsIndepSet (I : Set (Fin n)))
    (hX : G.IsIndepSet (X : Set (Fin n))) (outside : Disjoint I X) (inside : B ⊆ I)
    (blocks : ∀ x ∈ X, ∀ y ∈ I, Lone G x y → y ∈ B) :
    I.card + X.card ≤ n - G.cliqueTransversalNumber + B.card := by
  classical
  have hR : G.IsIndepSet ((I \ B : Finset (Fin n)) : Set (Fin n)) := by
    intro a ha b hb ne
    exact hI (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1 ne
  have dis : Disjoint X (I \ B) := Finset.disjoint_left.mpr fun _ hx hy =>
    Finset.disjoint_left.mp outside (mem_sdiff.mp hy).1 hx
  have bound := free_pair G X (I \ B) hX hR (by
    intro x hx y hy adj
    by_contra no
    exact (mem_sdiff.mp hy).2 (blocks x hx y (mem_sdiff.mp hy).1 ⟨adj,no⟩))
  have lim : (X ∪ (I \ B)).card ≤ n := by simpa using card_le_univ (X ∪ (I \ B))
  rw [card_union_of_disjoint dis] at bound lim
  have part := card_sdiff_add_card_eq_card inside
  omega

/-- The bare neighbors of a vertex can accompany any independent set of its neighbors. -/
private theorem independent_at_root {u : Fin n} {P Y : Finset (Fin n)}
    (bare : ∀ x ∈ P, Lone G u x) (near : ∀ x ∈ Y, G.Adj u x)
    (indep : G.IsIndepSet (Y : Set (Fin n))) :
    G.IsIndepSet ((P ∪ Y : Finset (Fin n)) : Set (Fin n)) := by
  have sep := full_nbhd_disj_lone G u Y P near (by
    intro x hx
    refine ⟨(bare x hx).1, ?_⟩
    rintro ⟨z, hzu, hzx⟩
    exact (bare x hx).2 ⟨z,hzu.symm,hzx.symm⟩)
  intro x hx y hy ne
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · exact sep.2 _ hx _ hy
  · exact sep.1 _ hx _ hy
  · exact fun h => sep.1 _ hy _ hx h.symm
  · exact indep hx hy ne

/-- All exact bare-support classes containing the same root can be exchanged at once. -/
theorem support_class_bound {I : Finset (Fin n)} (hI : G.IsIndepSet (I : Set (Fin n)))
    (u : Fin n) (F : Finset (Finset (Fin n)))
    (root : ∀ A ∈ F, u ∈ A) (inside : ∀ A ∈ F, A ⊆ I) :
    I.card + (∑ A ∈ F, (supportClass G I A).card) ≤
      n - G.cliqueTransversalNumber + (F.biUnion id).card := by
  classical
  let X := F.biUnion (supportClass G I)
  have describe (x : Fin n) (hx : x ∈ X) :
      x ∉ I ∧ ∃ A ∈ F, bareSupport G I x = A := by
    obtain ⟨A, hA, h⟩ := mem_biUnion.mp hx
    exact ⟨mem_compl.mp (mem_filter.mp h).1, A, hA, (mem_filter.mp h).2⟩
  have bare (x : Fin n) (hx : x ∈ X) : Lone G x u := by
    obtain ⟨_, A, hA, heq⟩ := describe x hx
    exact (mem_filter.mp (heq ▸ root A hA : u ∈ bareSupport G I x)).2
  have hX : G.IsIndepSet (X : Set (Fin n)) := by
    intro x hx y hy _ hxy
    exact (bare x hx).2 ⟨y,hxy,(bare y hy).1.symm⟩
  have rank := exchange_count hI hX
    (Finset.disjoint_left.mpr (fun x hi hx => (describe x hx).1 hi))
    (B := F.biUnion id)
    (by intro y hy; obtain ⟨A,hA,h⟩ := mem_biUnion.mp hy; exact inside A hA h)
    (by
      intro x hx y hy hbare
      obtain ⟨_, A, hA, heq⟩ := describe x hx
      exact mem_biUnion.mpr ⟨A,hA,heq ▸ (mem_filter.mpr ⟨hy,hbare⟩ : y ∈ bareSupport G I x)⟩)
  have pair : (F : Set (Finset (Fin n))).PairwiseDisjoint (supportClass G I) := by
    intro A _ C _ ne
    exact Finset.disjoint_left.mpr fun x ha hc =>
      ne ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hc).2)
  simpa only [X, card_biUnion pair] using rank

/-- If a first group uses all the available exchange slack, every additional independent
family of neighbors of the root needs different bare neighbors outside the first blockers. -/
theorem matching_after_exchange {I B P Y : Finset (Fin n)} {u : Fin n}
    (hI : G.IsIndepSet (I : Set (Fin n))) (inside : B ⊆ I)
    (outside : Disjoint I (P ∪ Y)) (separate : Disjoint P Y)
    (bare : ∀ x ∈ P, Lone G u x) (near : ∀ x ∈ Y, G.Adj u x)
    (indep : G.IsIndepSet (Y : Set (Fin n)))
    (blocks : ∀ x ∈ P, ∀ y ∈ I, Lone G x y → y ∈ B)
    (tight : n - G.cliqueTransversalNumber + B.card ≤ I.card + P.card) :
    ∃ f : Fin n → Fin n, Set.InjOn f (Y : Set (Fin n)) ∧
      ∀ x ∈ Y, f x ∈ I \ B ∧ Lone G x (f x) := by
  classical
  let N (x : Fin n) := (I \ B).filter (Lone G x)
  have hall (S : Finset (Fin n)) (hs : S ⊆ Y) : S.card ≤ (S.biUnion N).card + 0 := by
    let C := S.biUnion N
    have hC : C ⊆ I \ B := by
      intro y hy
      obtain ⟨x, _, hn⟩ := mem_biUnion.mp hy
      exact (mem_filter.mp hn).1
    have hdis : Disjoint B C := Finset.disjoint_left.mpr fun y hb hc => (mem_sdiff.mp (hC hc)).2 hb
    have hps : Disjoint P S := separate.mono_right hs
    have hiS : G.IsIndepSet (S : Set (Fin n)) := fun _ hx _ hy ne => indep (hs hx) (hs hy) ne
    have both := independent_at_root bare (fun x hx => near x (hs hx)) hiS
    have sub : P ∪ S ⊆ P ∪ Y := union_subset_union_right hs
    have rank := exchange_count hI both (outside.mono_right sub) (B := B ∪ C)
      (union_subset inside (fun y hy => (mem_sdiff.mp (hC hy)).1))
      (by
        intro x hx y hy hxy
        rcases mem_union.mp hx with hp | hS
        · exact mem_union_left _ (blocks x hp y hy hxy)
        · by_cases hb : y ∈ B
          · exact mem_union_left _ hb
          · exact mem_union_right _ (mem_biUnion.mpr
              ⟨x,hS,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hy,hb⟩,hxy⟩⟩))
    rw [card_union_of_disjoint hps, card_union_of_disjoint hdis] at rank
    change S.card ≤ C.card + 0
    omega
  obtain ⟨M,f,hM,hcard,inject,valid⟩ :=
    hall_with_defect n 0 Y (I \ B) N (fun _ _ => filter_subset _ _) hall
  have eq : M = Y := eq_of_subset_of_card_le hM (by omega)
  subst M
  exact ⟨f,inject,fun x hx => mem_filter.mp (valid x hx)⟩

/-- Excess copies of a bare-neighbor set cost capacity at each of its vertices. -/
theorem repeated_support_bound {I : Finset (Fin n)} (hI : G.IsIndepSet (I : Set (Fin n)))
    (u : Fin n) (F : Finset (Finset (Fin n))) (root : ∀ A ∈ F, u ∈ A)
    (inside : ∀ A ∈ F, A ⊆ I) :
    I.card + (∑ A ∈ F, ((supportClass G I A).card - (A.card - 1))) ≤
      n - G.cliqueTransversalNumber + 1 := by
  classical
  let U := F.filter (fun A => A.card - 1 ≤ (supportClass G I A).card)
  have sub : U ⊆ F := filter_subset _ _
  have rk := support_class_bound hI u U (fun A hA => root A (sub hA)) (fun A hA => inside A (sub hA))
  have cover : U.biUnion id ⊆ insert u (U.biUnion (fun A => A.erase u)) := by
    intro y hy
    obtain ⟨A,hA,ha⟩ := mem_biUnion.mp hy
    by_cases e : y = u
    · exact mem_insert.mpr (Or.inl e)
    · exact mem_insert_of_mem (mem_biUnion.mpr ⟨A,hA,mem_erase.mpr ⟨e,ha⟩⟩)
  have unionLe : (U.biUnion id).card ≤ (∑ A ∈ U, (A.card - 1)) + 1 := by
    refine (card_le_card cover).trans ((card_insert_le ..).trans ?_)
    apply Nat.add_le_add_right
    have ub := card_biUnion_le (s := U) (t := fun A : Finset (Fin n) => A.erase u)
    exact ub.trans_eq (sum_congr rfl fun A hA => card_erase_of_mem (root A (sub hA)))
  have identity : (∑ A ∈ U, ((supportClass G I A).card - (A.card - 1))) +
      (∑ A ∈ U, (A.card - 1)) = ∑ A ∈ U, (supportClass G I A).card := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun A hA => Nat.sub_add_cancel (mem_filter.mp hA).2)
  have same : (∑ A ∈ F, ((supportClass G I A).card - (A.card - 1))) =
      ∑ A ∈ U, ((supportClass G I A).card - (A.card - 1)) := by
    symm
    apply sum_subset sub
    intro A hA hu
    have miss : ¬ A.card - 1 ≤ (supportClass G I A).card :=
      fun h => hu (mem_filter.mpr ⟨hA,h⟩)
    omega
  omega

/-- All pages of one book require distinct fresh bare neighbors after a tight exchange. -/
theorem book_pages_require_distinct_blockers {I B P : Finset (Fin n)} {u v : Fin n}
    (four : G.CliqueFree 4) (edge : G.Adj u v) (hu : u ∈ I)
    (hI : G.IsIndepSet (I : Set (Fin n))) (inside : B ⊆ I)
    (outside : Disjoint I P) (bare : ∀ x ∈ P, Lone G u x)
    (blocks : ∀ x ∈ P, ∀ y ∈ I, Lone G x y → y ∈ B)
    (tight : n - G.cliqueTransversalNumber + B.card ≤ I.card + P.card) :
    let pages := univ.filter (fun x => G.Adj u x ∧ G.Adj v x)
    ∃ f : Fin n → Fin n, Set.InjOn f (pages : Set (Fin n)) ∧
      ∀ x ∈ pages, f x ∈ I \ B ∧ Lone G x (f x) := by
  classical
  let Y := univ.filter (fun x => G.Adj u x ∧ G.Adj v x)
  have page (x : Fin n) (h : x ∈ Y) : G.Adj u x ∧ G.Adj v x := (mem_filter.mp h).2
  have dis : Disjoint I (P ∪ Y) := by
    apply Finset.disjoint_left.mpr
    intro x hx h
    rcases mem_union.mp h with hp | hy
    · exact Finset.disjoint_left.mp outside hx hp
    · exact hI hu hx (page x hy).1.ne (page x hy).1
  have sep : Disjoint P Y := Finset.disjoint_left.mpr
    (fun x hp hy => (bare x hp).2 ⟨v,edge,(page x hy).2.symm⟩)
  have all : G.CliqueFreeOn Set.univ (3+1) := fun _ _ => four _
  have link : G.CliqueFreeOn (G.neighborSet u) 3 := by
    simpa using (SimpleGraph.CliqueFreeOn.of_succ G all (Set.mem_univ u))
  have ind : G.IsIndepSet (Y : Set (Fin n)) := by
    intro x hx y hy _ h
    apply link (t := {v,x,y}) ?_ (is3Clique_triple_iff.mpr ⟨(page x hx).2,(page y hy).2,h⟩)
    simp only [coe_insert, coe_singleton, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨edge,(page x hx).1,(page y hy).1⟩
  exact matching_after_exchange hI inside dis sep bare (fun x h => (page x h).1) ind blocks tight

end Erdos151.BareBookMatching
