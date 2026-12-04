import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Nat.Find

/-! Restoring signed ordinary clauses alongside previously satisfiable signed
not-all-equal rows. A representative is chosen from each row, all distinct. -/

namespace Erdos151.ClauseRestoration

private def Walk {P : Type*} (edge : P → P → Prop) (root : P → Prop) : ℕ → P → Prop
  | 0, x => root x
  | n+1, x => ∃ y, edge x y ∧ Walk edge root n y

private def Reaches {P : Type*} (edge : P → P → Prop) (root : P → Prop) (x : P) :=
  ∃ n, Walk edge root n x

private def along {P : Type*} (next : P → P) (step : P → Bool) (seed : P → Bool) :
    ℕ → P → Bool
  | 0, x => seed x
  | n+1, x => along next step seed n (next x) ^^ step x

private theorem propagate {P : Type*} (edge : P → P → Prop) (root : P → Prop)
    (weight : P → P → Bool) (seed : P → Bool) :
    ∃ c : P → Bool,
      (∀ x, root x → c x = seed x) ∧
      (∀ x, ¬ Reaches edge root x → c x = seed x) ∧
      ∀ x, Reaches edge root x → ¬ root x →
        ∃ y, edge x y ∧ c x = (c y ^^ weight x y) := by
  classical
  let depth (x : P) := if h : Reaches edge root x then Nat.find h else 0
  have rootZero (x : P) (hr : root x) : depth x = 0 := by
    have h : Reaches edge root x := ⟨0, hr⟩
    have le := Nat.find_min' h (show Walk edge root 0 x from hr)
    simp only [depth, dif_pos h]
    omega
  have descend (x : P) (h : Reaches edge root x) (nr : ¬ root x) :
      ∃ y, edge x y ∧ depth y + 1 = depth x := by
    have hx : depth x = Nat.find h := dif_pos h
    have w : Walk edge root (depth x) x := hx ▸ Nat.find_spec h
    cases eq : depth x with
    | zero =>
      rw [eq] at w
      exact (nr w).elim
    | succ n =>
      rw [eq] at w
      obtain ⟨y, xy, wy⟩ := w
      have hy : Reaches edge root y := ⟨n, wy⟩
      have hdy : depth y = Nat.find hy := dif_pos hy
      have lo := Nat.find_min' hy wy
      have back : Walk edge root (Nat.find hy + 1) x := ⟨y, xy, Nat.find_spec hy⟩
      have hi := Nat.find_min' h back
      exact ⟨y, xy, by omega⟩
  let next (x : P) := if h : Reaches edge root x ∧ ¬ root x then
      (descend x h.1 h.2).choose else x
  let step (x : P) := weight x (next x)
  let c (x : P) := along next step seed (depth x) x
  refine ⟨c, ?_, ?_, ?_⟩
  · intro x hr
    simp [c, rootZero x hr, along]
  · intro x h
    simp [c, depth, h, along]
  · intro x hx nr
    have h := And.intro hx nr
    have spec : edge x (next x) ∧ depth (next x) + 1 = depth x := by
      simpa [next, h] using (descend x hx nr).choose_spec
    refine ⟨next x, spec.1, ?_⟩
    change along next step seed (depth x) x =
      (along next step seed (depth (next x)) (next x) ^^ weight x (next x))
    rw [← spec.2]
    rfl

/-- Signed rows with an SDR admit all the ordinary OR constraints whenever the
NAE subfamily already has a solution. The proof also works on infinite types. -/
theorem mixed_of_representatives {I P : Type*} (mem : I → P → Prop)
    (ordinary : I → Prop) (sign : I → P → Bool)
    (rep : I → P) (distinct : Function.Injective rep) (owns : ∀ i, mem i (rep i))
    (old : P → Bool)
    (valid : ∀ i, ¬ ordinary i → ∃ x y, mem i x ∧ mem i y ∧
      (old x ^^ sign i x) ≠ (old y ^^ sign i y)) :
    ∃ c : P → Bool,
      (∀ i, ordinary i → ∃ x, mem i x ∧ (c x ^^ sign i x) = true) ∧
      ∀ i, ¬ ordinary i → ∃ x y, mem i x ∧ mem i y ∧
        (c x ^^ sign i x) ≠ (c y ^^ sign i y) := by
  classical
  let root (x : P) := ∃ i, rep i = x ∧ ordinary i
  let edge (x y : P) := ∃ i, rep i = x ∧ ¬ ordinary i ∧ mem i y
  let weight (x y : P) := if h : edge x y then
    true ^^ sign h.choose x ^^ sign h.choose y else false
  let seed (x : P) := if h : root x then !(sign h.choose x) else old x
  obtain ⟨c, fixed, preserved, repair⟩ := propagate edge root weight seed
  have same (x : P) (hu : ¬ Reaches edge root x) : c x = old x := by
    have nr : ¬ root x := fun hr => hu ⟨0, hr⟩
    simp [preserved x hu, seed, nr]
  refine ⟨c, ?_, ?_⟩
  · intro i hi
    have hr : root (rep i) := ⟨i, rfl, hi⟩
    have ei : hr.choose = i := distinct hr.choose_spec.1
    refine ⟨rep i, owns i, ?_⟩
    rw [fixed _ hr]
    simp [seed, hr, ei]
  · intro i hi
    by_cases hx : Reaches edge root (rep i)
    · have nr : ¬ root (rep i) := by
        rintro ⟨j, eq, hj⟩
        exact hi ((distinct eq) ▸ hj)
      obtain ⟨y, e, colors⟩ := repair _ hx nr
      have ei : e.choose = i := distinct e.choose_spec.1
      have hy : mem i y := ei ▸ e.choose_spec.2.2
      refine ⟨rep i, y, owns i, hy, ?_⟩
      rw [colors]
      simp only [weight, dif_pos e, ei]
      cases c y <;> cases sign i (rep i) <;> cases sign i y <;> decide
    · obtain ⟨a, b, ha, hb, split⟩ := valid i hi
      have clean (z : P) (hz : mem i z) : ¬ Reaches edge root z := by
        rintro ⟨n, w⟩
        exact hx ⟨n+1, z, ⟨i, rfl, hi, hz⟩, w⟩
      exact ⟨a, b, ha, hb, by rwa [same a (clean a ha), same b (clean b hb)]⟩


/-- Width at least k and at most k occurrences of each variable imply Hall's
condition. The width and degree tests apply to all rows together. -/
theorem representatives_of_width {I P : Type*} [Fintype I] [DecidableEq P]
    (rows : I → Finset P) (k : ℕ) (positive : 0 < k)
    (width : ∀ i, k ≤ (rows i).card)
    (degree : ∀ x, (Finset.univ.filter (fun i => x ∈ rows i)).card ≤ k) :
    ∃ rep : I → P, Function.Injective rep ∧ ∀ i, rep i ∈ rows i := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' rows).mp
  intro s
  let u := s.biUnion rows
  have above (i : I) (hi : i ∈ s) : k ≤ (u.bipartiteAbove (fun i x => x ∈ rows i) i).card := by
    apply (width i).trans (Finset.card_le_card ?_)
    intro x hx
    exact (Finset.mem_bipartiteAbove _).mpr ⟨Finset.mem_biUnion.mpr ⟨i, hi, hx⟩, hx⟩
  have below (x : P) (_ : x ∈ u) :
      (s.bipartiteBelow (fun i x => x ∈ rows i) x).card ≤ k := by
    apply (Finset.card_le_card ?_).trans (degree x)
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_bipartiteBelow _).mp hi).2⟩
  have bound := Finset.card_nsmul_le_card_nsmul (fun i x => x ∈ rows i) above below
  simp only [nsmul_eq_mul] at bound
  exact (Nat.mul_le_mul_right_iff positive).mp bound

end Erdos151.ClauseRestoration
