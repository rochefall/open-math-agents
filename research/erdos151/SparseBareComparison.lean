import FormalConjectures.ErdosProblems.«151»
import Mathlib

/-! Bare-edge and independence bounds for the clique-transversal number of a finite graph. -/

namespace Erdos151.SparseBareComparison

open Finset SimpleGraph
open scoped BigOperators Classical

variable {V : Type}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f29c9f5d6c9a47b6d440eb78150d0b1fcf526ecd/proofs/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R1.H1.lean#L14-L15 (via LTS Wiki)
private def Lone (G : SimpleGraph V) (x y : V) : Prop :=
  G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z

/-- Members of I incident to no bare edge anywhere in the graph. -/
noncomputable def cleanMembers [Fintype V] (G : SimpleGraph V) (I : Finset V) :=
  I.filter (fun i => ∀ x, ¬ Lone G x i)

/-- The bare neighbors of x in I. -/
noncomputable def contacts (G : SimpleGraph V) (I : Finset V) (x : V) :=
  I.filter (Lone G x)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f29c9f5d6c9a47b6d440eb78150d0b1fcf526ecd/proofs/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R1.H1.lean#L17-L18 (via LTS Wiki)
private theorem lone_symm {G : SimpleGraph V} {x y : V} (h : Lone G x y) : Lone G y x :=
  ⟨h.1.symm, fun ⟨z, hy, hx⟩ => h.2 ⟨z, hx, hy⟩⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f29c9f5d6c9a47b6d440eb78150d0b1fcf526ecd/proofs/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R1.H1.lean#L21-L23 (via LTS Wiki)
private def Free (G : SimpleGraph V) (F : Finset V) : Prop :=
  (∀ a ∈ F, ∀ b ∈ F, ¬ Lone G a b) ∧
  (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f29c9f5d6c9a47b6d440eb78150d0b1fcf526ecd/proofs/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R1.H1.lean#L25-L27 (via LTS Wiki)
private theorem indep_no_adj {G : SimpleGraph V} {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) {x y : V} (hx : x ∈ I) (hy : y ∈ I) : ¬ G.Adj x y :=
  fun h => hI hx hy h.ne h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f29c9f5d6c9a47b6d440eb78150d0b1fcf526ecd/proofs/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R1.H1.lean#L29-L32 (via LTS Wiki)
private theorem free_of_indep {G : SimpleGraph V} {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) : Free G I :=
  ⟨fun _ ha _ hb h => indep_no_adj hI ha hb h.1,
   fun _ ha _ hb _ _ h => indep_no_adj hI ha hb h.1⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f29c9f5d6c9a47b6d440eb78150d0b1fcf526ecd/proofs/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R1.H1.lean#L34-L37 (via LTS Wiki)
private theorem free_subset {G : SimpleGraph V} {A B : Finset V} (h : A ⊆ B) (hf : Free G B) :
    Free G A :=
  ⟨fun a ha b hb => hf.1 a (h ha) b (h hb),
   fun a ha b hb c hc => hf.2 a (h ha) b (h hb) c (h hc)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f29c9f5d6c9a47b6d440eb78150d0b1fcf526ecd/proofs/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R1.H1.lean#L41-L72 (via LTS Wiki)
private theorem free_extend {G : SimpleGraph V} {I J B X : Finset V}
    (hB : Free G B) (hsub : B ⊆ I ∪ J)
    (hI : G.IsIndepSet (I : Set V)) (hX : G.IsIndepSet (X : Set V))
    (hl : ∀ x ∈ X, ∀ y ∈ B, y ∈ I → ¬ Lone G x y)
    (hj : ∀ x ∈ X, ∀ y ∈ B, y ∈ J → ¬ G.Adj x y) : Free G (B ∪ X) := by
  have cross (x) (hx : x ∈ X) (y) (hy : y ∈ B) : ¬ Lone G x y := by
    rcases mem_union.mp (hsub hy) with hi | hj'
    · exact hl x hx y hy hi
    · exact fun h => hj x hx y hy hj' h.1
  have tri (x) (hx : x ∈ X) (a) (ha : a ∈ B) (b) (hb : b ∈ B)
      (hxa : G.Adj x a) (hxb : G.Adj x b) : ¬ G.Adj a b := by
    have haI := (mem_union.mp (hsub ha)).resolve_right (fun h => hj x hx a ha h hxa)
    have hbI := (mem_union.mp (hsub hb)).resolve_right (fun h => hj x hx b hb h hxb)
    exact indep_no_adj hI haI hbI
  constructor
  · intro a ha b hb h
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact hB.1 a ha b hb h
    · exact cross b hb a ha (lone_symm h)
    · exact cross a ha b hb h
    · exact indep_no_adj hX ha hb h.1
  · intro a ha b hb c hc ⟨hab, hac, hbc⟩
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb <;>
      rcases mem_union.mp hc with hc | hc
    · exact hB.2 a ha b hb c hc ⟨hab, hac, hbc⟩
    · exact tri c hc a ha b hb hac.symm hbc.symm hab
    · exact tri b hb a ha c hc hab.symm hbc hac
    · exact indep_no_adj hX hb hc hbc
    · exact tri a ha b hb c hc hab hac hbc
    · exact indep_no_adj hX ha hc hac
    · exact indep_no_adj hX ha hb hab
    · exact indep_no_adj hX ha hb hab

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f29c9f5d6c9a47b6d440eb78150d0b1fcf526ecd/proofs/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R1.H1.lean#L74-L78 (via LTS Wiki)
private theorem clique_small {G : SimpleGraph V} (hG : G.CliqueFree 4) {A : Finset V}
    (hA : G.IsClique (A : Set V)) : A.card ≤ 3 := by
  by_contra h
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq (show 4 ≤ A.card by omega)
  exact hG B (G.isNClique_iff.mpr ⟨IsClique.subset hBA hA, hB⟩)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f29c9f5d6c9a47b6d440eb78150d0b1fcf526ecd/proofs/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R1.H1.lean#L80-L89 (via LTS Wiki)
private theorem clique_insert_of_adj [DecidableEq V] {G : SimpleGraph V} {A : Finset V} {x : V}
    (hA : G.IsClique (A : Set V)) (hx : ∀ y ∈ A, G.Adj x y) :
    G.IsClique ((insert x A : Finset V) : Set V) := by
  intro a ha b hb hab
  simp only [Finset.mem_coe, mem_insert] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact (hab (ha.trans hb.symm)).elim
  · rw [ha]; exact hx b hb
  · rw [hb]; exact (hx a ha).symm
  · exact hA ha hb hab

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f29c9f5d6c9a47b6d440eb78150d0b1fcf526ecd/proofs/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R1.H1.lean#L91-L119 (via LTS Wiki)
private theorem free_neighbors [Fintype V] {G : SimpleGraph V} (hG : G.CliqueFree 4) (v : V) :
    Free G (univ.filter (G.Adj v)) := by
  constructor
  · intro a ha b hb hab
    exact hab.2 ⟨v, (mem_filter.mp ha).2.symm, (mem_filter.mp hb).2.symm⟩
  · intro a ha b hb c hc ⟨hab, hac, hbc⟩
    have hT : G.IsClique (({a,b,c} : Finset V) : Set V) := by
      apply clique_insert_of_adj (clique_insert_of_adj (by simp) ?_) ?_
      · intro y hy
        obtain rfl := mem_singleton.mp hy
        exact hbc
      · intro y hy
        rcases mem_insert.mp hy with rfl | hy
        · exact hab
        · obtain rfl := mem_singleton.mp hy
          exact hac
    have hQ := clique_insert_of_adj hT (x := v) (by
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact (mem_filter.mp ha).2
      rcases mem_insert.mp hy with rfl | hy
      · exact (mem_filter.mp hb).2
      obtain rfl := mem_singleton.mp hy
      exact (mem_filter.mp hc).2)
    have hc4 := clique_small hG hQ
    have hne₁ := (mem_filter.mp ha).2.ne
    have hne₂ := (mem_filter.mp hb).2.ne
    have hne₃ := (mem_filter.mp hc).2.ne
    simp [hne₁, hne₂, hne₃, hab.ne, hac.ne, hbc.ne] at hc4

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f29c9f5d6c9a47b6d440eb78150d0b1fcf526ecd/proofs/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R1.H1.lean#L121-L130 (via LTS Wiki)
private theorem sum_filter_counts (R : V → V → Prop)
    (hR : ∀ a b, R a b ↔ R b a) (A B : Finset V) :
    (∑ x ∈ A, (B.filter (R x)).card) = ∑ y ∈ B, (A.filter (R y)).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro x hx
  rw [hR x y]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f29c9f5d6c9a47b6d440eb78150d0b1fcf526ecd/proofs/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R1.H1.lean#L132-L137 (via LTS Wiki)
private theorem sum_mem_count {A B : Finset V} (h : B ⊆ A) :
    (∑ x ∈ A, if x ∈ B then (1 : ℕ) else 0) = B.card := by
  have heq : A.filter (· ∈ B) = B := by
    ext x
    exact ⟨fun hx => (mem_filter.mp hx).2, fun hx => mem_filter.mpr ⟨h hx, hx⟩⟩
  rw [← Finset.sum_filter, heq, ← card_eq_sum_ones]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f29c9f5d6c9a47b6d440eb78150d0b1fcf526ecd/proofs/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R1.H1.lean#L139-L141 (via LTS Wiki)
private theorem no_mem_of_card_zero {A : Finset V} (h : A.card = 0) {x : V} : x ∉ A := by
  rw [card_eq_zero.mp h]
  exact notMem_empty x

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f29c9f5d6c9a47b6d440eb78150d0b1fcf526ecd/proofs/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R1.H1.lean#L143-L144 (via LTS Wiki)
private theorem disjoint_compl_of_subset [Fintype V] {A B C : Finset V} (hA : A ⊆ C) (hB : B ⊆ Cᶜ) :
    Disjoint A B := Finset.disjoint_left.mpr fun _ hx hy => mem_compl.mp (hB hy) (hA hx)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f29c9f5d6c9a47b6d440eb78150d0b1fcf526ecd/proofs/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R1.H1.lean#L147-L365 (via LTS Wiki)
/-- The source charges a budget to every i in I. A vertex of I
with no incident bare edge leaves one unit of that budget unused. -/
private theorem weighted_count_with_clean [Fintype V] (G : SimpleGraph V) (hG : G.CliqueFree 4) (D : ℕ)
    (hcap : ∀ F, Free G F → F.card ≤ D) (I : Finset V) (hI : G.IsIndepSet (I : Set V)) :
    (∑ x : V, (2 - (I.filter (Lone G x)).card)) + (D + 1) * I.card + (D - G.indepNum) +
        (cleanMembers G I).card
      ≤ (D + 4) * D := by
  let candidates := univ.powerset.filter (fun F => I ⊆ F ∧ Free G F)
  have hcand : candidates.Nonempty := ⟨I, mem_filter.mpr
    ⟨mem_powerset.mpr (subset_univ _), Subset.rfl, free_of_indep hI⟩⟩
  obtain ⟨F, hFm, hFmax⟩ := Finset.exists_max_image candidates Finset.card hcand
  obtain ⟨hIF, hF⟩ := (mem_filter.mp hFm).2
  have hmax (A : Finset V) (hIA : I ⊆ A) (hA : Free G A) : A.card ≤ F.card :=
    hFmax A (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hIA, hA⟩)
  let J := F \ I
  let W := Fᶜ
  let dI (x : V) := (I.filter (Lone G x)).card
  let dJ (x : V) := (J.filter (G.Adj x)).card
  let A (j : V) := W.filter fun x => dI x = 0 ∧ J.filter (G.Adj x) = {j}
  let P (i : V) := W.filter fun x => dJ x = 0 ∧ I.filter (Lone G x) = {i}
  let Z := J.filter fun j => (F.filter (G.Adj j)).card = 0
  have hJ (x : V) (hx : x ∈ J) : x ∈ F := (mem_sdiff.mp hx).1
  have split (x : V) (hx : x ∈ F) : x ∈ I ∪ J := by
    by_cases hi : x ∈ I
    · exact mem_union_left _ hi
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx, hi⟩)
  have hFcap := hcap F hF
  have dIzero (x i : V) (hx : dI x = 0) (hi : i ∈ I) : ¬ Lone G x i :=
    fun h => no_mem_of_card_zero hx (mem_filter.mpr ⟨hi, h⟩)
  have dJzero (x j : V) (hx : dJ x = 0) (hj : j ∈ J) : ¬ G.Adj x j :=
    fun h => no_mem_of_card_zero hx (mem_filter.mpr ⟨hj, h⟩)
  have zerocase (x : V) (hx : x ∈ W) (hxi : dI x = 0) : dJ x ≠ 0 := by
    intro hxj
    have hX : G.IsIndepSet ((({x} : Finset V) : Set V)) := by simp
    have hU := free_extend hF split hI hX
      (by intro a ha i _ hi; rw [mem_singleton.mp ha]; exact dIzero x i hxi hi)
      (by intro a ha j _ hj; rw [mem_singleton.mp ha]; exact dJzero x j hxj hj)
    have h := hmax (F ∪ {x}) (fun a ha => mem_union_left _ (hIF ha)) hU
    simp [union_comm F, mem_compl.mp hx] at h
  have hAcard (j : V) (hj : j ∈ J) : (A j).card ≤ 2 := by
    have hadj (x : V) (hx : x ∈ A j) : G.Adj x j := by
      have heq := (mem_filter.mp hx).2.2
      exact (mem_filter.mp (show j ∈ J.filter (G.Adj x) by rw [heq]; simp)).2
    have hAcl : G.IsClique (A j : Set V) := by
      intro x hx y hy hxy
      by_contra hno
      let B := F.erase j
      let X : Finset V := {x,y}
      have hBs : B ⊆ F := erase_subset _ _
      have hXI : G.IsIndepSet (X : Set V) := by
        intro a ha b hb hab
        simp only [X, Finset.mem_coe, mem_insert, mem_singleton] at ha hb
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact (hab (ha.trans hb.symm)).elim
        · rw [ha, hb]; exact hno
        · rw [ha, hb]; exact fun h => hno h.symm
        · exact (hab (ha.trans hb.symm)).elim
      have hXA : X ⊆ A j := by
        intro a ha
        rcases mem_insert.mp ha with rfl | ha
        · exact hx
        · obtain rfl := mem_singleton.mp ha; exact hy
      have hU := free_extend (free_subset hBs hF) (fun a ha => split _ (hBs ha)) hI hXI
        (by intro a ha i _ hi; exact dIzero a i (mem_filter.mp (hXA ha)).2.1 hi)
        (by
          intro a ha b hb hbJ hab
          have heq := (mem_filter.mp (hXA ha)).2.2
          have hbj := mem_singleton.mp (heq ▸ mem_filter.mpr ⟨hbJ, hab⟩)
          exact (mem_erase.mp hb).1 hbj)
      have hIB : I ⊆ B := fun a ha => mem_erase.mpr
        ⟨fun he => (mem_sdiff.mp hj).2 (he ▸ ha), hIF ha⟩
      have hle := hmax (B ∪ X) (fun a ha => mem_union_left _ (hIB ha)) hU
      rw [card_union_of_disjoint (disjoint_compl_of_subset hBs (fun a ha => (mem_filter.mp (hXA ha)).1)),
        show B.card = F.card - 1 from card_erase_of_mem (hJ j hj), show X.card = 2 by simp [X, hxy]] at hle
      omega
    have hcl := clique_insert_of_adj hAcl (x := j) (fun x hx => (hadj x hx).symm)
    have h := clique_small hG hcl
    have hjA : j ∉ A j := fun h => mem_compl.mp (mem_filter.mp h).1 (hJ j hj)
    rw [card_insert_of_notMem hjA] at h
    omega
  have hPcard (i : V) (hi : i ∈ I) : (P i).card ≤ D - F.card + 1 := by
    let B := F.erase i
    have hBs : B ⊆ F := erase_subset _ _
    have hPi (x : V) (hx : x ∈ P i) : Lone G x i := by
      have heq := (mem_filter.mp hx).2.2
      exact (mem_filter.mp (show i ∈ I.filter (Lone G x) by rw [heq]; simp)).2
    have hpind : G.IsIndepSet (P i : Set V) := by
      intro x hx y hy _ hxy
      exact (hPi x hx).2 ⟨y, hxy, (hPi y hy).1.symm⟩
    have hU := free_extend (free_subset hBs hF) (fun a ha => split _ (hBs ha)) hI hpind
      (by
        intro a ha b hb hbI hab
        have heq := (mem_filter.mp ha).2.2
        have hbi := mem_singleton.mp (heq ▸ mem_filter.mpr ⟨hbI, hab⟩)
        exact (mem_erase.mp hb).1 hbi)
      (by intro a ha b _ hbJ; exact dJzero a b (mem_filter.mp ha).2.1 hbJ)
    have hle := hcap (B ∪ P i) hU
    rw [card_union_of_disjoint (disjoint_compl_of_subset hBs (fun a ha => (mem_filter.mp ha).1)),
      show B.card = F.card - 1 from card_erase_of_mem (hIF hi)] at hle
    change F.card - 1 + (P i).card ≤ D at hle
    omega
  have hiZ (x : V) (hx : x ∈ Z) (y : V) (hy : y ∈ F) : ¬ G.Adj x y := by
    intro h
    exact no_mem_of_card_zero (mem_filter.mp hx).2 (mem_filter.mpr ⟨hy, h⟩)
  have hIind : I.card + Z.card ≤ G.indepNum := by
    have hU : G.IsIndepSet ((I ∪ Z : Finset V) : Set V) := by
      intro x hx y hy hxy
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · exact hI hx hy hxy
      · exact fun h => hiZ y hy x (hIF hx) h.symm
      · exact hiZ x hx y (hIF hy)
      · exact hiZ x hx y (hJ _ (mem_filter.mp hy).1)
    have hdis : Disjoint I Z := Finset.disjoint_left.mpr fun _ hi hz =>
      (mem_sdiff.mp (mem_filter.mp hz).1).2 hi
    simpa only [card_union_of_disjoint hdis] using hU.card_le_indepNum
  have hRow (j : V) (hj : j ∈ J) : (W.filter (G.Adj j)).card + (A j).card ≤
      D + 1 + (if j ∈ Z then 1 else 0) := by
    have hdeg := hcap _ (free_neighbors hG j)
    have hpart : (F.filter (G.Adj j)).card + (W.filter (G.Adj j)).card =
        (univ.filter (G.Adj j)).card := by
      rw [← card_union_of_disjoint (disjoint_compl_of_subset (filter_subset _ _) (filter_subset _ _))]
      congr 1
      ext x
      simp only [mem_union, mem_filter, mem_compl, mem_univ, true_and]
      by_cases hx : x ∈ F <;> simp [hx]
    have ha := hAcard j hj
    by_cases hz : j ∈ Z
    · simp only [if_pos hz]; omega
    · simp only [if_neg hz, add_zero];
      have hp : 0 < (F.filter (G.Adj j)).card := by
        by_contra h
        exact hz (mem_filter.mpr ⟨hj, by omega⟩)
      omega
  have hPoint (x : V) (hx : x ∈ W) : 2 - dI x ≤ dJ x +
      (∑ j ∈ J, if x ∈ A j then 1 else 0) + (∑ i ∈ I, if x ∈ P i then 1 else 0) := by
    by_cases hxi : dI x = 0
    · have hp := zerocase x hx hxi
      by_cases hxj : dJ x = 1
      · obtain ⟨j, heq⟩ := card_eq_one.mp hxj
        have hj : j ∈ J := (mem_filter.mp (show j ∈ J.filter (G.Adj x) by rw [heq]; simp)).1
        have hxa : x ∈ A j := mem_filter.mpr ⟨hx, hxi, heq⟩
        have hb : 1 ≤ ∑ j ∈ J, if x ∈ A j then 1 else 0 := by
          simpa only [if_pos hxa] using
            (Finset.single_le_sum (fun j _ => Nat.zero_le (if x ∈ A j then 1 else 0)) hj)
        omega
      · omega
    · by_cases hxi' : dI x = 1
      · by_cases hxj : dJ x = 0
        · obtain ⟨i, heq⟩ := card_eq_one.mp hxi'
          have hi : i ∈ I := (mem_filter.mp (show i ∈ I.filter (Lone G x) by rw [heq]; simp)).1
          have hxp : x ∈ P i := mem_filter.mpr ⟨hx, hxj, heq⟩
          have hb : 1 ≤ ∑ i ∈ I, if x ∈ P i then 1 else 0 := by
            simpa only [if_pos hxp] using
              (Finset.single_le_sum (fun i _ => Nat.zero_le (if x ∈ P i then 1 else 0)) hi)
          omega
        · omega
      · omega
  have hAcount (j : V) : (∑ x ∈ W, if x ∈ A j then 1 else 0) = (A j).card := by
    exact sum_mem_count (filter_subset _ _)
  have hPcount (i : V) : (∑ x ∈ W, if x ∈ P i then 1 else 0) = (P i).card := by
    exact sum_mem_count (filter_subset _ _)
  let C := cleanMembers G I
  have charge (i : V) (hi : i ∈ I) :
      (P i).card + (if i ∈ C then 1 else 0) ≤ D - F.card + 1 := by
    by_cases hc : i ∈ C
    · have empty : P i = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        have singleton := (mem_filter.mp hx).2.2
        have contact : i ∈ I.filter (Lone G x) := by rw [singleton]; simp
        exact (mem_filter.mp hc).2 x (mem_filter.mp contact).2
      simp [empty,hc]
    · simpa [hc] using hPcard i hi
  have hOutside : (∑ x ∈ W, (2 - dI x)) + C.card ≤
      J.card * (D + 1) + Z.card + I.card * (D - F.card + 1) := by
    have raw : (∑ x ∈ W, (2 - dI x)) ≤
        (∑ j ∈ J, ((W.filter (G.Adj j)).card + (A j).card)) + ∑ i ∈ I, (P i).card := by
      calc
        _ ≤ ∑ x ∈ W, (dJ x + (∑ j ∈ J, if x ∈ A j then 1 else 0) +
            (∑ i ∈ I, if x ∈ P i then 1 else 0)) := Finset.sum_le_sum hPoint
        _ = (∑ j ∈ J, ((W.filter (G.Adj j)).card + (A j).card)) + ∑ i ∈ I, (P i).card := by
          simp only [Finset.sum_add_distrib]
          rw [show (∑ x ∈ W, dJ x) = ∑ j ∈ J, (W.filter (G.Adj j)).card from
            sum_filter_counts G.Adj (fun _ _ => ⟨Adj.symm, Adj.symm⟩) W J]
          rw [Finset.sum_comm (s := W) (t := J), Finset.sum_comm (s := W) (t := I)]
          simp only [hAcount, hPcount]
    have rows : (∑ j ∈ J, ((W.filter (G.Adj j)).card + (A j).card)) ≤ J.card*(D+1)+Z.card := by
      refine (Finset.sum_le_sum hRow).trans_eq ?_
      rw [Finset.sum_add_distrib, sum_mem_count (show Z ⊆ J from filter_subset _ _)]
      simp
    have paid : (∑ i ∈ I, (P i).card) + C.card ≤ I.card*(D-F.card+1) := by
      have sumCharges := Finset.sum_le_sum charge
      rw [Finset.sum_add_distrib, sum_mem_count (show C ⊆ I from filter_subset _ _)] at sumCharges
      simpa using sumCharges
    exact (Nat.add_le_add_right raw _).trans (by
      rw [Nat.add_assoc]
      exact Nat.add_le_add rows paid)
  have hInside : (∑ x ∈ F, (2 - dI x)) = 2 * F.card := by
    calc
      _ = ∑ _x ∈ F, (2 : ℕ) := by
        apply Finset.sum_congr rfl
        intro x hx
        have hz : I.filter (Lone G x) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro y hy
          exact hF.1 x hx y (hIF (mem_filter.mp hy).1) (mem_filter.mp hy).2
        simp [dI, hz]
      _ = _ := by simp [Nat.mul_comm]
  have hW : (∑ x : V, (2 - dI x)) = 2 * F.card + ∑ x ∈ W, (2 - dI x) := by
    rw [← hInside]
    exact (Finset.sum_compl_add_sum F _).symm.trans (Nat.add_comm _ _)
  have hIFcard := card_le_card hIF
  let gap := D - F.card
  have hGsplit : D = I.card + J.card + gap := by
    have hj := card_sdiff_of_subset hIF
    change J.card = F.card - I.card at hj
    dsimp [gap]
    omega
  have hJsplit : F.card = I.card + J.card := by
    have hj := card_sdiff_of_subset hIF
    change J.card = F.card - I.card at hj
    omega
  have hprod : I.card * gap ≤ (D+3) * gap :=
    Nat.mul_le_mul_right _ (by omega)
  have hAlpha : G.indepNum ≤ D := by
    apply csSup_le'
    show ∀ k ∈ {k : ℕ | ∃ s, G.IsNIndepSet k s}, k ≤ D
    intro k hk
    obtain ⟨s, hs⟩ := hk
    rw [← hs.card_eq]
    exact hcap s (free_of_indep hs.isIndepSet)
  have hBudget : (D + 4) * D = (D+1) * I.card + J.card * (D+1) + (D+3) * gap +
      2 * I.card + 2 * J.card + D := by
    calc
      _ = (D+1) * (I.card + J.card + gap) + 2 * (I.card + J.card + gap) + D := by
        rw [← hGsplit]; ring
      _ = _ := by ring
  change (∑ x ∈ W, (2 - dI x)) + C.card ≤ J.card * (D + 1) + Z.card + I.card * (gap + 1) at hOutside
  rw [Nat.mul_add I.card gap 1, Nat.mul_one] at hOutside
  change (∑ x : V, (2 - dI x)) + (D + 1) * I.card + (D - G.indepNum) + C.card ≤ _
  rw [hW, hBudget, hJsplit, Nat.mul_add]
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f29c9f5d6c9a47b6d440eb78150d0b1fcf526ecd/proofs/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R1.H1.lean#L371-L410 (via LTS Wiki)
private theorem free_compl_transversal {n : ℕ} {G : SimpleGraph (Fin n)} {U : Finset (Fin n)}
    (hU : Free G U) : G.IsCliqueTransversal Uᶜ := by
  intro s hs
  by_contra hmiss
  have hsU : s ⊆ U := by
    intro x hx
    by_contra hxU
    exact hmiss ⟨x, hx, Finset.mem_compl.mpr hxU⟩
  obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp (show 1 < s.card by
    have := hs.2
    omega)
  have hadj : G.Adj a b := hs.1.1 ha hb hab
  have heq : s = {a,b} := by
    apply Subset.antisymm
    · intro z hz
      by_contra he
      have hza : z ≠ a := fun h => he (Finset.mem_insert.mpr (Or.inl h))
      have hzb : z ≠ b := fun h => he (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
      exact hU.2 a (hsU ha) b (hsU hb) z (hsU hz)
        ⟨hadj, hs.1.1 ha hz hza.symm, hs.1.1 hb hz hzb.symm⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ha
      · obtain rfl := Finset.mem_singleton.mp hz
        exact hb
  have hl : Lone G a b := by
    refine ⟨hadj, ?_⟩
    rintro ⟨z, haz, hbz⟩
    have hzi : z ∉ s := by simp [heq, haz.ne', hbz.ne']
    have hins : G.IsClique ((insert z s : Finset (Fin n)) : Set (Fin n)) :=
      clique_insert_of_adj hs.1.1 (by
        intro t ht
        rw [heq] at ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact haz.symm
        · obtain rfl := Finset.mem_singleton.mp ht
          exact hbz.symm)
    have h := hs.1.2 hins (Finset.subset_insert _ _)
    exact hzi (h (Finset.mem_insert_self _ _))
  exact hU.1 a (hsU ha) b (hsU hb) hl

/-- The spanning subgraph consisting of the edges that belong to no triangle. -/
def bareGraph (G : SimpleGraph V) : SimpleGraph V where
  Adj := Lone G
  symm := ⟨fun _ _ h => lone_symm h⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

/-- Each edge incident with an independent set has exactly one endpoint in that set. -/
private theorem bare_incidence_le {n : ℕ} (G : SimpleGraph (Fin n))
    (I : Finset (Fin n)) (hI : G.IsIndepSet (I : Set (Fin n))) :
    (∑ x ∈ I, (univ.filter (Lone G x)).card) ≤ (bareGraph G).edgeFinset.card := by
  classical
  let B := bareGraph G
  have pair : (I : Set (Fin n)).PairwiseDisjoint (fun x => B.incidenceFinset x) := by
    intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro e he hf
    have hadj := B.adj_of_mem_incidenceSet hxy ((B.mem_incidenceFinset x e).mp he)
      ((B.mem_incidenceFinset y e).mp hf)
    exact hI hx hy hxy hadj.1
  have le : (I.biUnion (fun x => B.incidenceFinset x)).card ≤ B.edgeFinset.card := by
    apply card_le_card
    intro e he
    obtain ⟨x, _, hx⟩ := mem_biUnion.mp he
    exact B.incidenceFinset_subset x hx
  rw [card_biUnion pair] at le
  calc
    (∑ x ∈ I, (univ.filter (Lone G x)).card) = ∑ x ∈ I, (B.incidenceFinset x).card := by
      apply sum_congr rfl
      intro x _
      rw [B.card_incidenceFinset_eq_degree x, ← B.card_neighborFinset_eq_degree x]
      change (univ.filter (B.Adj x)).card = (B.neighborFinset x).card
      rw [B.neighborFinset_eq_filter]
    _ ≤ _ := le

/-- For a K4-free n-vertex graph, alpha is the independence number and beta is the
maximum number of vertices avoiding every nontrivial maximal clique. -/
theorem local_bare_count {n : ℕ} (G : SimpleGraph (Fin n)) (four : G.CliqueFree 4)
    (I : Finset (Fin n)) (hi : G.IsIndepSet (I : Set (Fin n))) (card : I.card = G.indepNum) :
    let beta := n - G.cliqueTransversalNumber
    2 * n + (cleanMembers G I).card ≤ (∑ x : Fin n, min 2 (contacts G I x).card) + beta * (beta - G.indepNum + 3) := by
  classical
  let beta := n - G.cliqueTransversalNumber
  change 2 * n + (cleanMembers G I).card ≤ (∑ x : Fin n, min 2 (contacts G I x).card) + beta * (beta - G.indepNum + 3)
  have cap (F : Finset (Fin n)) (hf : Free G F) : F.card ≤ beta := by
    have ht : G.cliqueTransversalNumber ≤ Fᶜ.card :=
      Nat.sInf_le ⟨_,free_compl_transversal hf,rfl⟩
    rw [card_compl, Fintype.card_fin] at ht
    have hk : F.card ≤ n := by simpa using card_le_univ F
    dsimp [beta]
    omega
  have alpha : G.indepNum ≤ beta := card ▸ cap I (free_of_indep hi)
  let d (x : Fin n) := (contacts G I x).card
  let C := cleanMembers G I
  change 2*n + C.card ≤ _
  have count := weighted_count_with_clean G four beta cap I hi
  change (∑ x : Fin n, (2 - d x)) + (beta + 1) * I.card + (beta - G.indepNum) + C.card ≤ (beta + 4) * beta at count
  rw [card] at count
  have cover : 2*n ≤ (∑ x : Fin n, (2-d x)) + ∑ x : Fin n, min 2 (d x) := by
    rw [← Finset.sum_add_distrib]
    have each (x : Fin n) : 2 ≤ (2-d x) + min 2 (d x) := by omega
    simpa [Nat.mul_comm] using (Finset.sum_le_sum (fun x (_ : x ∈ univ) => each x))
  have gap := Nat.sub_add_cancel alpha
  have identity : (beta + 4)*beta = (beta+1)*G.indepNum + (beta-G.indepNum) +
      beta*(beta-G.indepNum+3) := by nlinarith only [gap, congrArg (beta * ·) gap]
  change 2*n + C.card ≤ (∑ x : Fin n, min 2 (d x)) + beta*(beta-G.indepNum+3)
  omega

private theorem truncated_le_incidents {n : ℕ} (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) :
    (∑ x : Fin n, min 2 (contacts G I x).card) ≤
      ∑ x ∈ I, (univ.filter (Lone G x)).card := by
  classical
  refine (Finset.sum_le_sum (fun x (_ : x ∈ (univ : Finset (Fin n))) =>
    Nat.min_le_right 2 (contacts G I x).card)).trans ?_
  exact (sum_filter_counts (Lone G) (fun _ _ => ⟨lone_symm, lone_symm⟩) univ I).le

/-- A global upper bound on the usable crossing incidences is the total number of bare edges. -/
theorem independence_bare_count_of_maximum {n : ℕ} (G : SimpleGraph (Fin n)) (four : G.CliqueFree 4)
    (I : Finset (Fin n)) (hi : G.IsIndepSet (I : Set (Fin n))) (card : I.card = G.indepNum) :
    let beta := n - G.cliqueTransversalNumber
    2 * n + (cleanMembers G I).card ≤ (bareGraph G).edgeFinset.card + beta * (beta - G.indepNum + 3) := by
  have bound := local_bare_count G four I hi card
  exact bound.trans (Nat.add_le_add_right
    ((truncated_le_incidents G I).trans (bare_incidence_le G I hi)) _)

/-- Dropping the extra contribution from bare-isolated members of a maximum independent set. -/
theorem independence_bare_count {n : ℕ} (G : SimpleGraph (Fin n)) (four : G.CliqueFree 4) :
    let beta := n - G.cliqueTransversalNumber
    2 * n ≤ (bareGraph G).edgeFinset.card + beta * (beta - G.indepNum + 3) := by
  obtain ⟨I,hI⟩ := G.exists_isNIndepSet_indepNum
  exact (Nat.le_add_right _ _).trans
    (independence_bare_count_of_maximum G four I hI.isIndepSet hI.card_eq)

/-- With no bare edges, every vertex of a maximum independent set gives the extra unit. -/
theorem no_bare_count {n : ℕ} (G : SimpleGraph (Fin n)) (four : G.CliqueFree 4)
    (none : ∀ x y, ¬ (bareGraph G).Adj x y) :
    let beta := n - G.cliqueTransversalNumber
    2 * n + G.indepNum ≤ beta * (beta - G.indepNum + 3) := by
  classical
  obtain ⟨I,hI⟩ := G.exists_isNIndepSet_indepNum
  have core := local_bare_count G four I hI.isIndepSet hI.card_eq
  have clean : cleanMembers G I = I := by
    ext i
    simp only [cleanMembers, mem_filter, and_iff_left_iff_imp]
    intro _ x
    exact none x i
  have zero (x : Fin n) : (contacts G I x).card = 0 :=
    card_eq_zero.mpr (filter_eq_empty_iff.mpr (fun y _ => none x y))
  simpa only [clean, hI.card_eq, zero, Nat.min_zero, sum_const_zero, Nat.zero_add] using core

/-- The finite Ramsey upper bound H(n) ≤ 30 suffices in the five frontier orders. -/
theorem bound_of_order_ge_199 {n : ℕ} (G : SimpleGraph (Fin n)) (four : G.CliqueFree 4)
    (order : 199 ≤ n) (target : Erdos151.H n ≤ 30) (indep : 18 ≤ G.indepNum)
    (none : ∀ x y, ¬ (bareGraph G).Adj x y) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  by_contra! fail
  let beta := n - G.cliqueTransversalNumber
  have small : beta ≤ 29 := by dsimp [beta]; omega
  have diff : beta - G.indepNum + 3 ≤ 14 := by omega
  have count := no_bare_count G four none
  have prod := Nat.mul_le_mul small diff
  change 2 * n + G.indepNum ≤ beta * (beta - G.indepNum + 3) at count
  omega

/-- A failure with threshold at most thirty restricts both the independence number and
the maximum degree among the edges in no triangle. -/
theorem bounded_bare_frontier {n r : ℕ} (G : SimpleGraph (Fin n)) (four : G.CliqueFree 4)
    (target : Erdos151.H n ≤ 30) (cap : r ≤ 29)
    (degree : ∀ x, (univ.filter ((bareGraph G).Adj x)).card ≤ r)
    (test : 928 < 2*n + (29-r)*G.indepNum) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  classical
  by_contra! fail
  let beta := n - G.cliqueTransversalNumber
  have small : beta ≤ 29 := by dsimp [beta]; omega
  obtain ⟨I,hI⟩ := G.exists_isNIndepSet_indepNum
  have clean := free_compl_transversal (free_of_indep hI.isIndepSet)
  have tau : G.cliqueTransversalNumber ≤ Iᶜ.card := Nat.sInf_le ⟨_,clean,rfl⟩
  rw [card_compl,Fintype.card_fin,hI.card_eq] at tau
  have ilim : G.indepNum ≤ n := by simpa only [← hI.card_eq, Fintype.card_fin] using card_le_univ I
  have alpha : G.indepNum ≤ beta := by dsimp [beta]; omega
  have count := local_bare_count G four I hI.isIndepSet hI.card_eq
  have bound := truncated_le_incidents G I
  have deg (x : Fin n) : (univ.filter (Lone G x)).card ≤ r := by
    have equal : univ.filter (Lone G x) = univ.filter ((bareGraph G).Adj x) := by
      apply Finset.ext
      intro y
      constructor <;> intro h
      · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩
      · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩
    exact (congrArg Finset.card equal).le.trans (degree x)
  have inc : (∑ x ∈ I, (univ.filter (Lone G x)).card) ≤ I.card * r := by
    calc
      _ ≤ ∑ _x ∈ I, r := Finset.sum_le_sum (fun x _ => deg x)
      _ = _ := by simp
  rw [hI.card_eq] at inc
  have diff : beta - G.indepNum + 3 ≤ 32 - G.indepNum := by omega
  have product := Nat.mul_le_mul small diff
  have id1 : (29-r)*G.indepNum + G.indepNum*r = 29*G.indepNum := by
    rw [Nat.mul_comm G.indepNum r, ← Nat.add_mul, Nat.sub_add_cancel cap]
  have id2 : 29*(32-G.indepNum) + 29*G.indepNum = 928 := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  change 2*n + _ ≤ _ + beta*(beta-G.indepNum+3) at count
  omega

/-- Two missing independent vertices suffice if the bare-edge budget is small enough. -/
theorem two_short {n k : ℕ} (G : SimpleGraph (Fin n)) (four : G.CliqueFree 4)
    (near : k ≤ G.indepNum + 2)
    (sparse : (bareGraph G).edgeFinset.card + 4 * (k - 1) < 2*n) :
    G.cliqueTransversalNumber ≤ n - k := by
  classical
  by_contra! failure
  let beta := n - G.cliqueTransversalNumber
  have small : beta ≤ k-1 := by dsimp [beta]; omega
  have diff : beta - G.indepNum + 3 ≤ 4 := by omega
  have bound := independence_bare_count G four
  change 2*n ≤ (bareGraph G).edgeFinset.card + beta * (beta-G.indepNum+3) at bound
  have mul := Nat.mul_le_mul small diff
  omega

/-- The numerical Ramsey estimate in the LTS Wiki gives this explicit edge allowance. -/
theorem sparse_ramsey_bound {n : ℕ} (G : SimpleGraph (Fin n)) (four : G.CliqueFree 4)
    (ramsey : 4 * Erdos151.H n + 8 * ((n-32)/52) ≤ n)
    (near : Erdos151.H n ≤ G.indepNum + 2)
    (edges : (bareGraph G).edgeFinset.card ≤ n + 3 + 8*((n-32)/52)) (positive : 0 < Erdos151.H n) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  apply two_short G four near
  omega

end Erdos151.SparseBareComparison
