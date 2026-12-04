import FormalConjectures.ErdosProblems.«151»

/-! Boolean star elimination and reconstruction for the signed coloring
reduction in Erdos151-four-page.txt. -/
namespace Erdos151.FourPage
open Finset
open scoped Classical
noncomputable section

def Mixed (v : Fin 3 → Bool) : Prop := ∃ i j, v i ≠ v j

/-- A three-element center and, in some slots, an attached leaf with two outer points. -/
structure Stars (I P : Type*) where
  center : I → Fin 3 → P
  active : I → Fin 3 → Prop
  left : I → Fin 3 → P
  right : I → Fin 3 → P

namespace Stars

variable {I P : Type*} (S : Stars I P)

def At (i : I) (k : Fin 3) (p : P) (neg : Bool) : Prop :=
  (¬ S.active i k ∧ p = S.center i k ∧ neg = false) ∨
  (S.active i k ∧ (p = S.left i k ∨ p = S.right i k) ∧ neg = true)

def Seen (c : P → Bool) (i : I) (k : Fin 3) (b : Bool) : Prop :=
  ∃ p neg, S.At i k p neg ∧ (c p ^^ neg) = b

def Reduced (c : P → Bool) : Prop :=
  ∀ i, (∃ k, S.Seen c i k false) ∧ (∃ k, S.Seen c i k true)

def Original (c : P → Bool) : Prop :=
  ∀ i, Mixed (fun k => c (S.center i k)) ∧ ∀ k, S.active i k →
    ¬ (c (S.center i k) = c (S.left i k) ∧ c (S.center i k) = c (S.right i k))

def Connects (p : P) (z : I × Fin 3) : Prop :=
  S.active z.1 z.2 ∧ S.center z.1 z.2 = p

/-- Each connector is private to its own two rows. -/
def Private : Prop :=
  (∀ p z w, S.Connects p z → S.Connects p w → z = w) ∧
  ∀ i k p n, S.At i k p n → ∀ z, ¬ S.Connects p z

private theorem own_iff {c : P → Bool} {i : I} {k : Fin 3} {b : Bool} :
    S.Seen c i k b ↔ if S.active i k then
      ¬ (b = c (S.left i k) ∧ b = c (S.right i k))
    else b = c (S.center i k) := by
  by_cases h : S.active i k
  · simp only [Seen,At,h,not_true_eq_false,false_and,false_or,true_and,if_true]
    constructor
    · rintro ⟨p,n,⟨hp,rfl⟩,eq⟩
      rcases hp with rfl | rfl <;> cases b <;> simp_all
    · intro hn
      by_cases hl : b = c (S.left i k)
      · refine ⟨S.right i k,true,⟨Or.inr rfl,rfl⟩,?_⟩
        cases b <;> cases e : c (S.right i k) <;> simp_all
      · refine ⟨S.left i k,true,⟨Or.inl rfl,rfl⟩,?_⟩
        cases b <;> cases e : c (S.left i k) <;> simp_all
  · simp [Seen,At,h,eq_comm]

private theorem nonempty (c : P → Bool) (i : I) (k : Fin 3) : ∃ b, S.Seen c i k b := by
  by_cases h : S.active i k
  · exact ⟨_,S.left i k,true,Or.inr ⟨h,Or.inl rfl,rfl⟩,rfl⟩
  · exact ⟨_,S.center i k,false,Or.inl ⟨h,rfl,rfl⟩,rfl⟩

/-- Both colors possible somewhere in three nonempty sets of options
suffice to choose a mixed transversal. -/
theorem mixed_choices (ok : Fin 3 → Bool → Prop) (existsChoice : ∀ k, ∃ b, ok k b)
    (zero : ∃ k, ok k false) (one : ∃ k, ok k true) :
    ∃ f : Fin 3 → Bool, Mixed f ∧ ∀ k, ok k (f k) := by
  classical
  obtain ⟨a,ha⟩ := zero
  obtain ⟨b,hb⟩ := one
  have pick {i j : Fin 3} (ne : i ≠ j) (hi : ok i false) (hj : ok j true) :
      ∃ f : Fin 3 → Bool, Mixed f ∧ ∀ k, ok k (f k) := by
    let f k := if k = i then false else if k = j then true else (existsChoice k).choose
    refine ⟨f, ⟨i,j,by simp [f,ne.symm]⟩, ?_⟩
    intro k
    by_cases h : k = i
    · simpa [f,h] using hi
    by_cases g : k = j
    · simpa [f,h,g,ne.symm] using hj
    · simpa [f,h,g] using (existsChoice k).choose_spec
  by_cases ne : a = b
  · subst b
    obtain ⟨j,hj⟩ := exists_ne a
    obtain ⟨c,hc⟩ := existsChoice j
    cases c
    · exact pick hj hc hb
    · exact pick hj.symm ha hc
  · exact pick ne ha hb

theorem project (c : P → Bool) (h : S.Original c) : S.Reduced c := by
  intro i
  obtain ⟨⟨a,b,diff⟩,leaf⟩ := h i
  have seen (k) : S.Seen c i k (c (S.center i k)) := by
    rw [own_iff]
    split
    next hk => exact leaf k hk
    next => rfl
  have sa := seen a
  have sb := seen b
  cases ea : c (S.center i a) <;> cases eb : c (S.center i b) <;> simp_all
  all_goals first | exact ⟨⟨a,sa⟩,⟨b,sb⟩⟩ | exact ⟨⟨b,sb⟩,⟨a,sa⟩⟩

/-- Reconstruct the private connectors while preserving every boundary value. -/
theorem lift (priv : S.Private) (c : P → Bool) (h : S.Reduced c) :
    ∃ d : P → Bool, S.Original d ∧ ∀ i k p n, S.At i k p n → d p = c p := by
  classical
  have select (i : I) := mixed_choices (S.Seen c i) (S.nonempty c i) (h i).1 (h i).2
  let f i := (select i).choose
  let d p := if e : ∃ z, S.Connects p z then f e.choose.1 e.choose.2 else c p
  have outside i k p n (hp : S.At i k p n) : d p = c p := by
    have absent : ¬ ∃ z, S.Connects p z := fun ⟨z,hz⟩ => priv.2 i k p n hp z hz
    exact dif_neg absent
  have center (i k) : d (S.center i k) = f i k := by
    by_cases hk : S.active i k
    · have yes : ∃ z, S.Connects (S.center i k) z := ⟨(i,k),hk,rfl⟩
      have eq := priv.1 _ _ (i,k) yes.choose_spec ⟨hk,rfl⟩
      dsimp only [d]
      rw [dif_pos yes,eq]
    · have seen := (select i).choose_spec.2 k
      have eq := (S.own_iff.mp seen)
      have value : f i k = c (S.center i k) := by simpa [hk,f] using eq
      exact (outside i k _ false (Or.inl ⟨hk,rfl,rfl⟩)).trans value.symm
  refine ⟨d,?_,outside⟩
  intro i
  constructor
  · simpa only [center] using (select i).choose_spec.1
  · intro k hk
    rw [center, outside i k _ true (Or.inr ⟨hk,Or.inl rfl,rfl⟩),
      outside i k _ true (Or.inr ⟨hk,Or.inr rfl,rfl⟩)]
    have seen := (select i).choose_spec.2 k
    simpa [f,hk] using S.own_iff.mp seen

theorem projection_exact (priv : S.Private) :
    (∃ c, S.Original c) ↔ ∃ c, S.Reduced c :=
  ⟨fun ⟨c,h⟩ => ⟨c,S.project c h⟩, fun ⟨c,h⟩ =>
    (S.lift priv c h).imp (fun _ p => p.1)⟩

end Stars

/-- For the other two sides of a triangle after a two-page side is
selected as its connector. Multiplicities are given in increasing order. -/
def PairBudget (a b : ℕ) : Prop :=
  a ≤ 2 ∨ (a ≤ 3 ∧ b ≤ 6) ∨ b ≤ 4

def reciprocal (d : ℕ) : ℚ := 1 / (d : ℚ)

private theorem anti {d m : ℕ} (hd : 0 < d) (h : d ≤ m) :
    reciprocal m ≤ reciprocal d :=
  one_div_le_one_div_of_le (by exact_mod_cast hd) (by exact_mod_cast h)

theorem pair_charge {a b : ℕ} (ha : 0 < a) (ab : a ≤ b) (ok : PairBudget a b) :
    (1/2 : ℚ) < reciprocal a + reciprocal b ∨ ((a = 4 ∧ b = 4) ∨ (a = 3 ∧ b = 6)) := by
  have hb : 0 < b := by omega
  rcases ok with h | ⟨h,j⟩ | h
  · have bound := anti ha h
    have pos : 0 < reciprocal b := by unfold reciprocal; positivity
    left
    exact lt_of_le_of_lt (show (1/2 : ℚ) ≤ reciprocal a from bound) (lt_add_of_pos_right _ pos)
  · by_cases a3 : a = 3
    · by_cases b6 : b = 6
      · exact Or.inr (Or.inr ⟨a3,b6⟩)
      · have first := anti ha h
        have second := anti hb (show b ≤ 5 by omega)
        norm_num [reciprocal] at first second ⊢
        left; linarith
    · have first := anti ha (show a ≤ 2 by omega)
      have second := anti hb j
      norm_num [reciprocal] at first second ⊢
      left; linarith
  · by_cases a4 : a = 4
    · exact Or.inr (Or.inl ⟨a4,by omega⟩)
    · have first := anti ha (show a ≤ 3 by omega)
      have second := anti hb h
      norm_num [reciprocal] at first second ⊢
      left; linarith

/-- If the matched rows and their closed variable set have equal sizes,
all row and column inequalities are equalities. -/
theorem tight_weights {R P : Type*} (rows : Finset R) (points : Finset P)
    (w : R → P → ℚ) (size : rows.card = points.card)
    (row : ∀ i ∈ rows, 1 ≤ ∑ p ∈ points, w i p)
    (col : ∀ p ∈ points, (∑ i ∈ rows, w i p) ≤ 1) :
    (∀ i ∈ rows, (∑ p ∈ points, w i p) = 1) ∧
    (∀ p ∈ points, (∑ i ∈ rows, w i p) = 1) := by
  classical
  have eq : (∑ i ∈ rows, (1 : ℚ)) = ∑ p ∈ points, (1 : ℚ) := by simp [size]
  have lo := Finset.sum_le_sum row
  have hi := Finset.sum_le_sum col
  have exchange : (∑ i ∈ rows, ∑ p ∈ points, w i p) = ∑ p ∈ points, ∑ i ∈ rows, w i p := sum_comm
  constructor
  · intro i hi'
    by_contra! ne
    have more := Finset.sum_lt_sum row ⟨i,hi',lt_of_le_of_ne (row i hi') ne.symm⟩
    linarith
  · intro p hp
    by_contra! ne
    have less := Finset.sum_lt_sum col ⟨p,hp,lt_of_le_of_ne (col p hp) ne⟩
    linarith

/-- An unfinished star with pins of only one sign retains three free
variables if each center/leaf triangle contains at most one pin. -/
theorem pinned_star_width (leaves centerPins leafPins : ℕ)
    (hasLeaf : 1 ≤ leaves) (center : centerPins ≤ 1) (leaf : leafPins ≤ leaves)
    (unfinished : centerPins = 0 ∨ leafPins = 0) :
    3 ≤ (3 + leaves) - (centerPins + leafPins) := by omega

private def along {P : Type*} (next : P → P) (weight seed : P → Bool) : ℕ → P → Bool
  | 0,x => seed x
  | d+1,x => along next weight seed d (next x) ^^ weight x

/-- Extend a colored set backward along chosen shortest-path successors. -/
theorem extend_roots {P : Type*} (next : P → P) (depth : P → ℕ) (weight seed : P → Bool)
    (step : ∀ x, depth x ≠ 0 → depth (next x) + 1 = depth x) :
    ∃ c : P → Bool, (∀ x, depth x = 0 → c x = seed x) ∧
      ∀ x, depth x ≠ 0 → c x = (c (next x) ^^ weight x) := by
  refine ⟨fun x => along next weight seed (depth x) x,?_,?_⟩
  · intro x h
    simp [h,along]
  · intro x h
    change along next weight seed (depth x) x = (along next weight seed (depth (next x)) (next x) ^^ weight x)
    rw [← step x h]
    rfl

theorem opposite_literals (x y sx sy : Bool) (h : x = (y ^^ (true ^^ sx ^^ sy))) :
    (x ^^ sx) ≠ (y ^^ sy) := by
  cases y <;> cases sx <;> cases sy <;> simp_all

end
end Erdos151.FourPage
