import FormalConjectures.ErdosProblems.«151»

/-! Complete a bounded-occurrence signed four-uniform system to a regular
one. The regular coloring input is a consequence of Thomassen's weighted
even directed cycle theorem, as proved in the accompanying note. -/
namespace Erdos151.SignedFour
open Finset
open scoped Classical
noncomputable section

structure System (P L : Type) where
  points : L → Finset P
  lines : P → Finset L
  inc : ∀ p l, p ∈ points l ↔ l ∈ lines p
  neg : L → P → Bool

def Colorable {P L} (D : System P L) : Prop :=
  ∃ c : P → Bool, ∀ l, ∃ p ∈ D.points l, ∃ q ∈ D.points l,
    (c p ^^ D.neg l p) ≠ (c q ^^ D.neg l q)

def RegularInput : Prop :=
  ∀ (P L : Type) [Fintype P] [Fintype L] (D : System P L),
    (∀ l, (D.points l).card = 4) → (∀ p, (D.lines p).card = 4) → Colorable D

namespace System

variable {P L : Type} (D : System P L)

private def fixedLayer {X : Type} (i : Fin 4) : X ↪ (X × Fin 4) :=
  ⟨fun x => (x,i),fun _ _ h => congrArg Prod.fst h⟩

private def fixedPoint (p : P) : Fin 4 ↪ (P × Fin 4) :=
  ⟨fun i => (p,i),fun _ _ h => congrArg Prod.snd h⟩

abbrev Deficient := {p : P // (D.lines p).card < 4}
abbrev NewLine := (L × Fin 4) ⊕ D.Deficient

private def oldLine (i : Fin 4) : L ↪ D.NewLine :=
  ⟨fun l => Sum.inl (l,i),fun _ _ h => congrArg Prod.fst (Sum.inl.inj h)⟩

private def pts : D.NewLine → Finset (P × Fin 4)
  | .inl (l,i) => (D.points l).map (fixedLayer i)
  | .inr p => univ.map (fixedPoint p.1)

private def lns (p : P) (i : Fin 4) : Finset D.NewLine :=
  let old := (D.lines p).map (D.oldLine i)
  if h : (D.lines p).card < 4 then insert (Sum.inr ⟨p,h⟩) old else old

private theorem in_old (p : P) (i j : Fin 4) (l : L) :
    Sum.inl (l,j) ∈ D.lns p i ↔ l ∈ D.lines p ∧ i = j := by
  simp only [lns]
  have old : Sum.inl (l,j) ∈ (D.lines p).map (D.oldLine i) ↔ l ∈ D.lines p ∧ i = j := by
    rw [mem_map]
    change (∃ a ∈ D.lines p, (Sum.inl (a,i) : D.NewLine) = Sum.inl (l,j)) ↔ _
    simp
  split <;> simp [old]

private theorem in_new (p : P) (i : Fin 4) (z : D.Deficient) :
    Sum.inr z ∈ D.lns p i ↔ p = z.1 := by
  simp only [lns]
  split
  next h => simp [oldLine,Subtype.ext_iff,eq_comm]
  next h =>
    simp only [mem_map,oldLine,reduceCtorEq,and_false,exists_false]
    exact ⟨False.elim,fun e => h (e ▸ z.2)⟩

def lift : System (P × Fin 4) D.NewLine where
  points := D.pts
  lines p := D.lns p.1 p.2
  inc := by
    rintro ⟨p,i⟩ (⟨l,j⟩|z)
    · rw [in_old]
      change (p,i) ∈ (D.points l).map (fixedLayer j) ↔ _
      rw [mem_map]
      change (∃ a ∈ D.points l, (a,j) = (p,i)) ↔ _
      simp [D.inc,eq_comm]
    · rw [in_new]
      change (p,i) ∈ univ.map (fixedPoint z.1) ↔ _
      rw [mem_map]
      change (∃ k ∈ (univ : Finset (Fin 4)), (z.1,k) = (p,i)) ↔ _
      simp [eq_comm]
  neg l p := match l with
    | .inl (t,_) => D.neg t p.1
    | .inr _ => false

theorem lift_width (h : ∀ l, (D.points l).card = 4) :
    ∀ l, (D.lift.points l).card = 4 := by
  rintro (⟨l,i⟩|z) <;> simp [lift,pts,h]

theorem lift_degree (p : P) (i : Fin 4) : (D.lift.lines (p,i)).card =
    if (D.lines p).card < 4 then (D.lines p).card+1 else (D.lines p).card := by
  simp only [lift,lns]
  split <;> simp [oldLine]

theorem restrict (h : Colorable D.lift) : Colorable D := by
  obtain ⟨c,h⟩ := h
  refine ⟨fun p => c (p,0),?_⟩
  intro l
  obtain ⟨x,hx,y,hy,ne⟩ := h (.inl (l,0))
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
  exact ⟨a,ha,b,hb,ne⟩

theorem bounded_uniform [Fintype P] [Fintype L] (regular : RegularInput)
    (width : ∀ l, (D.points l).card = 4) (degree : ∀ p, (D.lines p).card ≤ 4) :
    Colorable D := by
  apply D.restrict
  apply D.lift.restrict
  apply D.lift.lift.restrict
  apply D.lift.lift.lift.restrict
  apply regular _ _ _ (D.lift.lift.lift.lift_width
    (D.lift.lift.lift_width (D.lift.lift_width (D.lift_width width))))
  rintro ⟨⟨⟨⟨p,i⟩,j⟩,k⟩,l⟩
  have := degree p
  simp only [lift_degree]
  split_ifs <;> omega

/-- Trim each long row independently, then complete the resulting system. -/
theorem bounded [Fintype P] [Fintype L] (regular : RegularInput)
    (width : ∀ l, 4 ≤ (D.points l).card) (degree : ∀ p, (D.lines p).card ≤ 4) :
    Colorable D := by
  classical
  choose T sub size using fun l => exists_subset_card_eq (width l)
  let E : System P L := {
    points := T
    lines := fun p => (D.lines p).filter fun l => p ∈ T l
    inc := by
      intro p l
      simp only [mem_filter]
      exact ⟨fun h => ⟨(D.inc p l).mp (sub l h),h⟩,And.right⟩
    neg := D.neg }
  have ans := E.bounded_uniform regular size (fun p =>
    (card_le_card (filter_subset _ _)).trans (degree p))
  obtain ⟨c,h⟩ := ans
  refine ⟨c,fun l => ?_⟩
  obtain ⟨p,hp,q,hq,ne⟩ := h l
  exact ⟨p,sub l hp,q,sub l hq,ne⟩

end System
end
end Erdos151.SignedFour
