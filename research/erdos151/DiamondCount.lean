import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Linarith

/-! Exact diamond double counting for triangle-free induced-set estimates. -/

namespace Erdos151.DiamondCount
open Finset SimpleGraph
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertices adjacent to every vertex of the given finite set. -/
noncomputable def common (G : SimpleGraph V) (p : Finset V) : Finset V := by
  classical exact univ.filter (fun x => ∀ y ∈ p, G.Adj x y)

@[simp] theorem mem_common {G : SimpleGraph V} {p : Finset V} {x : V} :
    x ∈ common G p ↔ ∀ y ∈ p, G.Adj x y := by classical simp [common]

/-- Interchanging the two sides of a complete bipartite adjacency condition. -/
theorem swap_common {G : SimpleGraph V} {s t : Finset V} :
    t ⊆ common G s ↔ s ⊆ common G t := by
  constructor <;> intro h x hx <;> apply mem_common.mpr <;>
    intro y hy <;> exact (mem_common.mp (h hy) x hx).symm

/-- Two pages on the same edge cannot themselves form an edge in a K₄-free graph. -/
theorem pages_not_edge {G : SimpleGraph V} (hf : G.CliqueFree 4) {s t : Finset V}
    (hs : G.IsNClique 2 s) (ht : t.card = 2) (hp : t ⊆ common G s) :
    ¬G.IsNClique 2 t := by
  intro ht'
  have disj : Disjoint s t := Finset.disjoint_left.mpr (fun {_} hx hy =>
    (mem_common.mp (hp hy) _ hx).ne rfl)
  apply hf (s ∪ t)
  refine ⟨?_, by rw [Finset.card_union_of_disjoint disj,hs.2,ht]⟩
  intro a ha b hb ab
  have ha' : a ∈ s ∨ a ∈ t := Finset.mem_union.mp ha
  have hb' : b ∈ s ∨ b ∈ t := Finset.mem_union.mp hb
  rcases ha' with ha | ha <;> rcases hb' with hb | hb
  · exact hs.1 ha hb ab
  · exact (mem_common.mp (hp hb) a ha).symm
  · exact mem_common.mp (hp ha) b hb
  · exact ht'.1 ha hb ab

/-- Unordered nonedges of the host graph. -/
noncomputable def gaps (G : SimpleGraph V) : Finset (Finset V) := by
  classical exact univ.powersetCard 2 \ G.cliqueFinset 2

/-- Summing binomial(book size,2) on edges equals the number of edges among
common neighbors summed over nonedges. Both statements count each induced
diamond once. Summing instead over ordered pairs doubles both sides. -/
theorem diamond_count (G : SimpleGraph V) [DecidableRel G.Adj] (hf : G.CliqueFree 4) :
    (∑ s ∈ G.cliqueFinset 2, (common G s).card.choose 2) =
      ∑ t ∈ gaps G, ((G.cliqueFinset 2).filter (fun s => s ⊆ common G t)).card := by
  classical
  let R (s t : Finset V) := t ⊆ common G s
  have dcount := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
    (s:=G.cliqueFinset 2) (t:=gaps G)
  have left (s : Finset V) (hs : s ∈ G.cliqueFinset 2) :
      (gaps G).bipartiteAbove R s = (common G s).powersetCard 2 := by
    ext t
    simp only [Finset.mem_bipartiteAbove, R, gaps, Finset.mem_sdiff,
      Finset.mem_powersetCard, Finset.subset_univ, true_and, mem_cliqueFinset_iff]
    constructor
    · rintro ⟨⟨hc,-⟩,hp⟩
      exact ⟨hp,hc⟩
    · rintro ⟨hp,hc⟩
      exact ⟨⟨hc,pages_not_edge hf (mem_cliqueFinset_iff.mp hs) hc hp⟩,hp⟩
  have right (t : Finset V) : (G.cliqueFinset 2).bipartiteBelow R t =
      (G.cliqueFinset 2).filter (fun s => s ⊆ common G t) := by
    ext s
    simp only [Finset.mem_bipartiteBelow, R, Finset.mem_filter]
    exact and_congr_right (fun _ => swap_common)
  calc
    _ = ∑ s ∈ G.cliqueFinset 2, ((gaps G).bipartiteAbove R s).card := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [left s hs,Finset.card_powersetCard]
    _ = _ := by simpa only [right] using dcount

/-- A guaranteed nonnegative surplus in a coefficient may be valued at any
nonnegative rate no greater than its actual local price. -/
theorem price_surplus (η c δ A T : ℚ) (hc : η ≤ c) (hδ : 0 ≤ δ)
    (hA : T + c*δ ≤ A) : T + η*δ ≤ A := by
  exact (add_le_add_right (mul_le_mul_of_nonneg_right hc hδ) T).trans hA

/-- A global lower bound on the sum of true moments can replace the
individual moments after applying one common nonnegative price. -/
theorem aggregate {I : Type*} [Fintype I] (η : ℚ) (hη : 0≤η)
    (actual table moment base lower : I → ℚ)
    (localBound : ∀ i, table i + η*(moment i-base i) ≤ actual i)
    (globalBound : (∑ i, lower i) ≤ ∑ i, moment i) :
    (∑ i, (table i + η*(lower i-base i))) ≤ ∑ i, actual i := by
  have wh := mul_le_mul_of_nonneg_left (sub_le_sub_right globalBound (∑ i, base i)) hη
  calc
    _ = (∑ i, table i) + η*((∑ i, lower i)-(∑ i, base i)) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    _ ≤ (∑ i, table i) + η*((∑ i, moment i)-(∑ i, base i)) := add_le_add_right wh _
    _ = ∑ i, (table i + η*(moment i-base i)) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    _ ≤ _ := Finset.sum_le_sum (fun i _ => localBound i)

end Erdos151.DiamondCount
