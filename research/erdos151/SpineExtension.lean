import Mathlib

/-! Boolean extension at a shared edge. Pages are common neighbors of its endpoints.
The directed relation in the two-mark lemma can in particular be reachability
in a punctured link after orienting its precolored rim edges. -/

namespace Erdos151.SpineExtension

def Split (a b c : Bool) : Prop := ¬ (a = b ∧ b = c)

def Upper {V : Type*} (R : V → V → Prop) (t : V → Bool) : Prop :=
  ∀ ⦃x y⦄, R x y → t x = true → t y = true

/-- A rim edge of a bipartite link is one implication after switching bits. -/
theorem switched_rim (base rim x y : Bool) :
    Split (base ^^ x) ((!base) ^^ y) rim ↔
      (if base = rim then (y = true → x = true) else (x = true → y = true)) := by
  cases base <;> cases rim <;> cases x <;> cases y <;> simp [Split]

/-- Two marked spokes can share some color unless opposite base colors are
locked in the same strong component. -/
theorem two_marks {V : Type*} (R : V → V → Prop) (refl : ∀ x, R x x)
    (trans : ∀ ⦃x y z⦄, R x y → R y z → R x z) (b : V → Bool) (i j : V) :
    (∃ t, Upper R t ∧ (b i ^^ t i) = (b j ^^ t j)) ↔
      b i = b j ∨ ¬ (R i j ∧ R j i) := by
  classical
  constructor
  · rintro ⟨t, ht, h⟩
    by_contra! bad
    obtain ⟨ne, ij, ji⟩ := bad
    have one := ht ij
    have two := ht ji
    cases hi : t i <;> cases hj : t j <;> simp_all
  · rintro (h | h)
    · exact ⟨fun _ => false, by intro x y _ hh; contradiction, by simpa using h⟩
    · by_cases same : b i = b j
      · exact ⟨fun _ => false, by intro x y _ hh; contradiction, by simpa using same⟩
      have up (s : V) : Upper R (fun x => decide (R s x)) := by
        intro x y xy hx
        simp only [decide_eq_true_eq] at hx ⊢
        exact trans hx xy
      by_cases ij : R i j
      · have ji : ¬ R j i := fun ji => h ⟨ij,ji⟩
        refine ⟨_,up j,?_⟩
        simp only [ji, decide_false, Bool.xor_false, refl j, decide_true, Bool.xor_true]
        cases bi : b i <;> cases bj : b j <;> simp_all
      · refine ⟨_,up i,?_⟩
        simp only [ij, decide_false, Bool.xor_false, refl i, decide_true, Bool.xor_true]
        cases bi : b i <;> cases bj : b j <;> simp_all

/-- Split a page book if one side is constant on the small class of the other.
The second bipartition can be globally flipped without changing any rim. -/
theorem restore_book {P : Type*} (left right : P → Bool) (small common : Bool)
    (h : ∀ p, right p = small → left p = common) :
    ∃ spine flip : Bool, ∀ p, Split (left p) (right p ^^ flip) spine := by
  refine ⟨!common, (!small) ^^ common, ?_⟩
  intro p
  have hp := h p
  cases small <;> cases common <;> cases hl : left p <;> cases hr : right p <;>
    simp_all [Split]

/-- At most five pages put at most two in one bipartition class. -/
theorem small_fiber {P : Type*} [Fintype P] (b : P → Bool) (size : Fintype.card P ≤ 5) :
    ∃ s : Bool, (Finset.univ.filter (fun p => b p = s)).card ≤ 2 := by
  classical
  have eq : (Finset.univ.filter (fun p => b p = false)).card +
      (Finset.univ.filter (fun p => b p = true)).card = Fintype.card P := by
    simpa [Bool.not_eq_false] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset P))
        (p := fun x => b x = false))
  by_cases h : (Finset.univ.filter (fun p => b p = false)).card ≤ 2
  · exact ⟨false,h⟩
  · exact ⟨true,by omega⟩

/-- All selected spokes can take a prescribed common color exactly when
there is no implication path from a required one to a required zero. -/
theorem prescribed_class {V : Type*} (R : V → V → Prop) (refl : ∀ x, R x x)
    (trans : ∀ ⦃x y z⦄, R x y → R y z → R x z) (b : V → Bool) (S : V → Prop) (c : Bool) :
    (∃ t, Upper R t ∧ ∀ x, S x → (b x ^^ t x) = c) ↔
      ∀ i j, S i → S j → b i ≠ c → b j = c → ¬ R i j := by
  classical
  constructor
  · rintro ⟨t,up,hit⟩ i j si sj hi hj ij
    have ei := hit i si
    have ej := hit j sj
    have imp := up ij
    cases c <;> cases bi : b i <;> cases bj : b j <;>
      cases ti : t i <;> cases tj : t j <;> simp_all
  · intro sep
    let t (x : V) := decide (∃ i, S i ∧ b i ≠ c ∧ R i x)
    refine ⟨t,?_,?_⟩
    · intro x y xy hx
      change decide _ = true at hx ⊢
      obtain ⟨i,si,bi,ix⟩ := of_decide_eq_true hx
      exact decide_eq_true ⟨i,si,bi,trans ix xy⟩
    · intro x sx
      by_cases bx : b x = c
      · have no : ¬ ∃ i, S i ∧ b i ≠ c ∧ R i x := by
          rintro ⟨i,si,bi,ix⟩
          exact sep i x si sx bi bx ix
        simp [t,no,bx]
      · have yes : ∃ i, S i ∧ b i ≠ c ∧ R i x := ⟨x,sx,bx,refl x⟩
        cases c <;> cases h : b x <;> simp_all [t]

/-- Five-page restoration, expressed on the left-link reachability relation.
Separate marks can be ordered independently in at least one direction. -/
theorem five_page_extension {P V : Type*} [Fintype P] (mark : P → V)
    (R : V → V → Prop) (refl : ∀ x, R x x) (trans : ∀ ⦃x y z⦄, R x y → R y z → R x z)
    (left : V → Bool) (right : P → Bool) (size : Fintype.card P ≤ 5)
    (separate : ∀ i j, i ≠ j → ¬ (R (mark i) (mark j) ∧ R (mark j) (mark i))) :
    ∃ t, Upper R t ∧ ∃ spine flip : Bool,
      ∀ p, Split (left (mark p) ^^ t (mark p)) (right p ^^ flip) spine := by
  classical
  obtain ⟨s,hs⟩ := small_fiber right size
  let f := Finset.univ.filter (fun p => right p = s)
  have mem (p : P) : p ∈ f ↔ right p = s := by simp [f]
  change f.card ≤ 2 at hs
  suffices w : ∃ t, Upper R t ∧ ∃ c, ∀ p ∈ f, (left (mark p) ^^ t (mark p)) = c by
    obtain ⟨t,up,c,h⟩ := w
    exact ⟨t,up,restore_book _ right s c (fun p hp => h p ((mem p).2 hp))⟩
  by_cases two : f.card = 2
  · obtain ⟨i,j,ne,eq⟩ := Finset.card_eq_two.1 two
    obtain ⟨t,up,h⟩ := (two_marks R refl trans left (mark i) (mark j)).2
      (Or.inr (separate i j ne))
    refine ⟨t,up,left (mark j) ^^ t (mark j),?_⟩
    intro p hp
    rw [eq] at hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact h
    · have e := Finset.mem_singleton.mp hp
      rw [e]
  · have one : f.card ≤ 1 := by omega
    refine ⟨fun _ => false, by intro x y _ hh; contradiction, ?_⟩
    by_cases ex : f.Nonempty
    · obtain ⟨i,hi⟩ := ex
      exact ⟨left (mark i), fun p hp => by rw [Finset.card_le_one.1 one p hp i hi]; simp⟩
    · exact ⟨false, fun p hp => (ex ⟨p,hp⟩).elim⟩

/-- A host with its two deleted vertices distinguished. -/
inductive Site (V : Type*) where
  | u | v | old (x : V)
  deriving DecidableEq

def paint {V : Type*} (rim : V → V → Bool) (left right : V → Bool) (spine : Bool) :
    Site V → Site V → Bool
  | .old x, .old y => rim x y
  | .u, .old x | .old x, .u => left x
  | .v, .old x | .old x, .v => right x
  | _, _ => spine

def SplitsOn {X : Type*} (G : SimpleGraph X) (color : X → X → Bool) : Prop :=
  ∀ x y z, G.Adj x y → G.Adj y z → G.Adj z x →
    Split (color x y) (color y z) (color z x)

/-- All four types of host triangles are covered by the constructed edge coloring. -/
theorem paint_graph {V : Type*} (G : SimpleGraph (Site V)) (rim : V → V → Bool)
    (symm : ∀ x y, rim x y = rim y x) (l r : V → Bool) (s : Bool)
    (ext : ∀ x y z, G.Adj (.old x) (.old y) → G.Adj (.old y) (.old z) →
      G.Adj (.old z) (.old x) → Split (rim x y) (rim y z) (rim z x))
    (leftRims : ∀ x y, G.Adj .u (.old x) → G.Adj .u (.old y) →
      G.Adj (.old x) (.old y) → Split (l x) (l y) (rim x y))
    (rightRims : ∀ x y, G.Adj .v (.old x) → G.Adj .v (.old y) →
      G.Adj (.old x) (.old y) → Split (r x) (r y) (rim x y))
    (pages : ∀ x, G.Adj .u (.old x) → G.Adj .v (.old x) → Split (l x) (r x) s) :
    SplitsOn G (paint rim l r s) := by
  intro x y z hxy hyz hzx
  cases x <;> cases y <;> cases z <;> simp_all only [paint, SimpleGraph.irrefl] <;>
    grind [Split, SimpleGraph.adj_comm]

def rimStep {V : Type*} (G : SimpleGraph (Site V)) (rim : V → V → Bool) (base : V → Bool)
    (x y : V) : Prop :=
  G.Adj .u (.old x) ∧ G.Adj .u (.old y) ∧ G.Adj (.old x) (.old y) ∧ rim x y ≠ base x

/-- An actual SimpleGraph extension with every exterior edge color preserved.
The separation hypothesis is directed reachability in the left punctured link. -/
theorem five_page_graph {V : Type*} (G : SimpleGraph (Site V))
    (rim : V → V → Bool) (symm : ∀ x y, rim x y = rim y x)
    (ext : ∀ x y z, G.Adj (.old x) (.old y) → G.Adj (.old y) (.old z) →
      G.Adj (.old z) (.old x) → Split (rim x y) (rim y z) (rim z x))
    (b d : V → Bool)
    (lb : ∀ x y, G.Adj .u (.old x) → G.Adj .u (.old y) → G.Adj (.old x) (.old y) → b x ≠ b y)
    (rb : ∀ x y, G.Adj .v (.old x) → G.Adj .v (.old y) → G.Adj (.old x) (.old y) → d x ≠ d y)
    (P : Type*) [Fintype P] (mark : P → V) (size : Fintype.card P ≤ 5)
    (covers : ∀ x, G.Adj .u (.old x) → G.Adj .v (.old x) → ∃ i, mark i = x)
    (separate : ∀ i j, i ≠ j →
      ¬ (Relation.ReflTransGen (rimStep G rim b) (mark i) (mark j) ∧
         Relation.ReflTransGen (rimStep G rim b) (mark j) (mark i))) :
    ∃ color, (∀ x y, color x y = color y x) ∧
      (∀ x y, color (.old x) (.old y) = rim x y) ∧ SplitsOn G color := by
  let R := Relation.ReflTransGen (rimStep G rim b)
  obtain ⟨t,up,s,f,hpages⟩ := five_page_extension mark R (fun _ => .refl)
    (fun ⦃_ _ _⦄ h k => h.trans k) b (fun i => d (mark i)) size separate
  refine ⟨paint rim (fun x => b x ^^ t x) (fun x => d x ^^ f) s,?_,by intros; rfl,?_⟩
  · intro x y
    cases x <;> cases y <;> first | rfl | exact symm _ _
  apply paint_graph G rim symm _ _ s ext
  · intro x y hx hy hxy
    have ne := lb x y hx hy hxy
    have byneg : b y = !(b x) := by cases ax : b x <;> cases ay : b y <;> simp_all
    rw [byneg, switched_rim]
    by_cases h : b x = rim x y
    · simp only [h,if_true]
      apply up (Relation.ReflTransGen.single (r := rimStep G rim b) ?_)
      exact ⟨hy,hx,hxy.symm,by rw [symm y x, ← h]; exact ne⟩
    · simp only [h,if_false]
      exact up (.single ⟨hx,hy,hxy,Ne.symm h⟩)
  · intro x y hx hy hxy
    have ne := rb x y hx hy hxy
    cases ax : d x <;> cases ay : d y <;> cases f <;> simp_all [Split]
  · intro x hx hy
    obtain ⟨i,rfl⟩ := covers x hx hy
    exact hpages i

/-- The two path links at six pages. Compute every pair of threshold states
in the Lean kernel; each has a common zero and a common one. -/
def leftMasks : List Nat := [25,24,26,30,22,6,38]
def rightMasks : List Nat := [11,10,14,30,28,20,52]

theorem six_page_barrier :
    ∀ x ∈ leftMasks, ∀ y ∈ rightMasks,
      ∃ i : Fin 6, ∃ j : Fin 6,
        x.testBit i = false ∧ y.testBit i = false ∧
        x.testBit j = true ∧ y.testBit j = true := by decide

/-- Composition of two path segments, each with one forbidden boundary pair. -/
theorem join_segments (a b c d x z : Bool) :
    (∃ y : Bool, ¬ (x = a ∧ y = b) ∧ ¬ (y = c ∧ z = d)) ↔
        (b ≠ c → ¬ (x = a ∧ z = d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases x <;> cases z <;> decide

private def permits (w : Nat) (constraints : List (Nat × Nat × Bool)) : Bool :=
  constraints.all fun (i,j,c) => !(w.testBit i == c && w.testBit j == c)

private def oddLeft := [(0,1,false),(1,2,false),(2,3,false),(3,4,true),(4,0,true)]
private def oddRight := [(0,2,false),(2,4,true),(4,1,true),(1,3,false),(3,0,true)]

theorem five_odd_barrier :
    ∀ x y : Fin 32, permits x oddLeft = true → permits y oddRight = true →
      ∃ i : Fin 5, ∃ j : Fin 5,
        x.val.testBit i = false ∧ y.val.testBit i = false ∧
        x.val.testBit j = true ∧ y.val.testBit j = true := by decide

/-- In the three pairings of four color classes every edge crosses twice.
The least of the three resulting routing costs is at most three up to 11 pages. -/
theorem eleven_routing_budget (r h₀ h₁ h₂ c₀ c₁ c₂ : ℕ) (pages : r ≤ 11)
    (h0 : 2*h₀+c₀ = 2*r) (h1 : 2*h₁+c₁ = 2*r) (h2 : 2*h₂+c₂ = 2*r)
    (sum : c₀+c₁+c₂ = 4*r) : h₀ ≤ 3 ∨ h₁ ≤ 3 ∨ h₂ ≤ 3 := by omega

/-- The auxiliary line on the two outside rim labels and the common point
ensures that a length-three gap admits this color on both endpoint spokes. -/
theorem short_gap (a b d hub : Bool) (row : Split a d hub) :
    ∃ x y : Bool, Split hub x a ∧ Split x y b ∧ Split y hub d := by
  cases a <;> cases b <;> cases d <;> cases hub <;> simp_all [Split, Bool.exists_bool]

end Erdos151.SpineExtension
