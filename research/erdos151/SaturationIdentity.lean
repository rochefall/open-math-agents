import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! Saturating a finite K₄-free graph and canceling neighbor degree deficits. -/

namespace Erdos151.SaturationIdentity
open Finset SimpleGraph

variable {V : Type*}

/-- Every nonedge of a maximal K₄-free graph has two adjacent common neighbors. -/
theorem common_edge_of_maximal {H : SimpleGraph V}
    (hm : Maximal (fun K : SimpleGraph V => K.CliqueFree 4) H)
    {x y : V} (hne : x ≠ y) (hxy : ¬ H.Adj x y) :
    ∃ a b : V, H.Adj a b ∧ H.Adj x a ∧ H.Adj x b ∧ H.Adj y a ∧ H.Adj y b := by
  classical
  obtain ⟨s,hxs,hys,hx,hy⟩ := exists_of_maximal_cliqueFree_not_adj (n:=3) hm hne hxy
  have hs : s.card=2 := by
    have h := hx.2
    rw [Finset.card_insert_of_notMem hxs] at h
    omega
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hs
  have xa : x≠a := by rintro rfl; simp at hxs
  have xb : x≠b := by rintro rfl; simp at hxs
  have ya : y≠a := by rintro rfl; simp at hys
  have yb : y≠b := by rintro rfl; simp at hys
  exact ⟨a,b,hx.1 (by simp) (by simp) hab, hx.1 (by simp) (by simp) xa,
    hx.1 (by simp) (by simp) xb, hy.1 (by simp) (by simp) ya,
    hy.1 (by simp) (by simp) yb⟩

/-- The vertex set is unchanged in passing to a saturated K₄-free supergraph. -/
theorem exists_saturated_extension [Finite V] (G : SimpleGraph V) (hf : G.CliqueFree 4) :
    ∃ H : SimpleGraph V, G ≤ H ∧ Maximal (fun K : SimpleGraph V => K.CliqueFree 4) H ∧
      ∀ x y : V, x ≠ y → ¬ H.Adj x y →
        ∃ a b : V, H.Adj a b ∧ H.Adj x a ∧ H.Adj x b ∧ H.Adj y a ∧ H.Adj y b := by
  classical
  obtain ⟨H,hGH,hm⟩ := @Finite.exists_le_maximal _ _ _ (fun K : SimpleGraph V => K.CliqueFree 4) G hf
  exact ⟨H,hGH,hm,fun _ _ he hn ↦ common_edge_of_maximal hm he hn⟩

/-- Summing neighbor weights counts the weight at each vertex its degree times. -/
theorem neighbor_weight [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℤ) :
    (∑ v : V, ∑ u ∈ G.neighborFinset v, w u) = ∑ u : V, (G.degree u : ℤ)*w u := by
  classical
  calc
    _ = ∑ v : V, ∑ u : V, if G.Adj v u then w u else 0 := by
      simp only [G.neighborFinset_eq_filter, Finset.sum_filter]
    _ = ∑ u : V, ∑ v : V, if G.Adj v u then w u else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u hu
      calc
        _ = ∑ v : V, if G.Adj u v then w u else 0 := by
          apply Finset.sum_congr rfl
          intro v hv
          by_cases h : G.Adj v u
          · simp [h, h.symm]
          · have hr : ¬G.Adj u v := fun huv => h huv.symm
            simp [h, hr]
        _ = ∑ _v ∈ G.neighborFinset u, w u := by
          simp only [G.neighborFinset_eq_filter, Finset.sum_filter]
        _ = _ := by simp [G.card_neighborFinset_eq_degree]

/-- For each vertex subtract its degree times its own deficit from the sum
of its neighbors' deficits. The total correction is exactly zero. -/
theorem degree_deficit_zero [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℤ) :
    (∑ v : V, ((∑ u ∈ G.neighborFinset v, (m-(G.degree u : ℤ))) -
      (G.degree v : ℤ)*(m-(G.degree v : ℤ)))) = 0 := by
  rw [Finset.sum_sub_distrib, neighbor_weight G (fun u => m - (G.degree u : ℤ)), sub_self]

/-- The number of two-step walks from v, counted by their middle or last vertex. -/
theorem sum_common [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (∑ u ∈ G.neighborFinset v, G.degree u) =
      ∑ z : V, ((G.neighborFinset v) ∩ G.neighborFinset z).card := by
  classical
  have swap := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
    (s:=G.neighborFinset v) (t:=(Finset.univ : Finset V))
  have ha (u : V) : Finset.univ.bipartiteAbove G.Adj u = G.neighborFinset u := by
    ext x
    simp [Finset.bipartiteAbove]
  have hb (z : V) : (G.neighborFinset v).bipartiteBelow G.Adj z =
      (G.neighborFinset v) ∩ G.neighborFinset z := by
    ext x
    simp [Finset.bipartiteBelow, G.adj_comm (u:=x) (v:=z)]
  simpa only [ha,hb,G.card_neighborFinset_eq_degree] using swap

/-- Lower bound for the two-step-walk count at an individual vertex. Its own
term is its degree, the adjacent terms are the degrees inside the link, and
every other vertex contributes at least two by saturation. -/
theorem local_neighbor_bound [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hm : Maximal (fun K : SimpleGraph V => K.CliqueFree 4) G) (v : V) :
    (∑ z : V, if z=v then G.degree v else if G.Adj v z then
        ((G.neighborFinset v) ∩ G.neighborFinset z).card else 2) ≤
      ∑ u ∈ G.neighborFinset v, G.degree u := by
  classical
  rw [sum_common]
  apply Finset.sum_le_sum
  intro z hz
  by_cases zv : z = v
  · subst z
    simp
  by_cases hadj : G.Adj v z
  · simp [zv,hadj]
  simp only [zv,hadj,if_false]
  obtain ⟨a,b,hab,hva,hvb,hza,hzb⟩ := common_edge_of_maximal hm (Ne.symm zv) hadj
  exact Finset.one_lt_card_iff.mpr ⟨a,b,by simp [hva,hza],by simp [hvb,hzb],hab.ne⟩

end Erdos151.SaturationIdentity
