import FormalConjectures.ErdosProblems.«151»

/-! Sampling triangle-free sets by rules local to triangles gives independent
survival events at the two endpoints of an ambient edge in no triangle. -/
namespace Erdos151.LocalSampling
open Finset SimpleGraph
open scoped Classical BigOperators
variable {n : ℕ} {Q : Type*}
local notation "V" => Fin n

def Bare (G : SimpleGraph V) (x y : V) : Prop :=
  G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z

/-- The coordinates used at x are x itself and the neighbors sharing a
triangle with x. No coordinate is read across a bare edge. -/
def support (G : SimpleGraph V) (x z : V) : Prop :=
  z = x ∨ ∃ y, G.Adj x z ∧ G.Adj x y ∧ G.Adj z y

theorem bare_disjoint (G : SimpleGraph V) {x y : V} (xy : Bare G x y)
    {z : V} (xz : support G x z) : ¬ support G y z := by
  intro yz
  obtain ⟨adj,no⟩ := xy
  rcases xz with rfl|⟨a,xa,xw,zw⟩
  · rcases yz with eq|⟨b,_,yb,xb⟩
    · exact adj.ne eq
    · exact no ⟨b,xb,yb⟩
  · rcases yz with rfl|⟨b,yb,_,_⟩
    · exact no ⟨a,xw,zw⟩
    · exact no ⟨z,xa,yb⟩

/-- A simple local rule: keep a marked vertex exactly when it lies in no
fully marked triangle. The other vertices of such a triangle are in its support. -/
def kept (G : SimpleGraph V) (marked : Q → Prop) (a : V → Q) (x : V) : Prop :=
  marked (a x) ∧ ¬ ∃ y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ marked (a y) ∧ marked (a z)

theorem kept_local (G : SimpleGraph V) (marked : Q → Prop) (x : V) {a b : V → Q}
    (same : ∀ z, support G x z → a z = b z) : kept G marked a x ↔ kept G marked b x := by
  have one {c d : V → Q} (agree : ∀ z, support G x z → c z = d z)
      (h : kept G marked c x) : kept G marked d x := by
    refine ⟨(agree x (Or.inl rfl)) ▸ h.1,?_⟩
    rintro ⟨y,z,xy,xz,yz,dy,dz⟩
    exact h.2 ⟨y,z,xy,xz,yz,(agree y (Or.inr ⟨z,xy,xz,yz⟩)) ▸ dy,
      (agree z (Or.inr ⟨y,xz,xy,yz.symm⟩)) ▸ dz⟩
  exact ⟨one same,one (fun z hz => (same z hz).symm)⟩

theorem kept_no_triangle (G : SimpleGraph V) (marked : Q → Prop) (a : V → Q)
    {x y z : V} (hx : kept G marked a x) (hy : kept G marked a y) (hz : kept G marked a z)
    (xy : G.Adj x y) (xz : G.Adj x z) : ¬ G.Adj y z :=
  fun yz => hx.2 ⟨y,z,xy,xz,yz,hy.1,hz.1⟩

private noncomputable def splice (M : V → Prop) (a b : V → Q) (z : V) : Q :=
  if M z then a z else b z

/-- Exact independence under uniformly independent labels, for any rule with
the stated locality. A coordinate swap is a bijective counting proof. -/
theorem local_counts [Fintype Q] (G : SimpleGraph V) (P : (V → Q) → V → Prop)
    (locality : ∀ x a b, (∀ z, support G x z → a z = b z) → (P a x ↔ P b x))
    {x y : V} (xy : Bare G x y) :
    Fintype.card {a : V → Q // P a x ∧ P a y} * Fintype.card (V → Q) =
      Fintype.card {a : V → Q // P a x} * Fintype.card {a : V → Q // P a y} := by
  classical
  let mix := splice (Q := Q) (support G x)
  have atX (a b : V → Q) : P (mix a b) x ↔ P a x :=
    locality _ _ _ (fun z hz => by simp [mix,splice,hz])
  have atY (a b : V → Q) : P (mix a b) y ↔ P b y :=
    locality _ _ _ (fun z hz => by
      have no : ¬ support G x z := fun h => bare_disjoint G xy h hz
      simp [mix,splice,no])
  have twice (a b : V → Q) : mix (mix a b) (mix b a) = a := by
    funext z
    by_cases h : support G x z <;> simp [mix,splice,h]
  let e : ({a : V → Q // P a x ∧ P a y} × (V → Q)) ≃
      ({a : V → Q // P a x} × {a : V → Q // P a y}) :=
    { toFun := fun ⟨a,b⟩ => (⟨mix a.val b,(atX _ _).2 a.property.1⟩,
          ⟨mix b a.val,(atY _ _).2 a.property.2⟩)
      invFun := fun ⟨a,b⟩ => (⟨mix a.val b.val,(atX _ _).2 a.property,(atY _ _).2 b.property⟩,
          mix b.val a.val)
      left_inv := by rintro ⟨a,b⟩; apply Prod.ext
                     · exact Subtype.ext (twice a.val b)
                     · exact twice b a.val
      right_inv := by rintro ⟨a,b⟩; apply Prod.ext
                      · exact Subtype.ext (twice a.val b.val)
                      · exact Subtype.ext (twice b.val a.val) }
  simpa only [Fintype.card_prod] using Fintype.card_congr e


private theorem free_if_clean (G : SimpleGraph V) (S : Finset V)
    (tri : ∀ {x y z}, x ∈ S → y ∈ S → z ∈ S → G.Adj x y → G.Adj x z → ¬ G.Adj y z)
    (clean : ∀ {x y}, x ∈ S → y ∈ S → ¬ Bare G x y) : G.IsCliqueTransversal Sᶜ := by
  intro K hk
  by_contra! no
  have ks {x} (hx : x ∈ K) : x ∈ S := by simpa using no x hx
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp hk.2
  have xy := hk.1.1 hx hy ne
  have pair (w : V) (hw : w ∈ K) : w = x ∨ w = y := by
    by_contra! neq
    exact tri (ks hx) (ks hy) (ks hw) xy (hk.1.1 hx hw neq.1.symm) (hk.1.1 hy hw neq.2.symm)
  apply clean (ks hx) (ks hy) ⟨xy,?_⟩
  rintro ⟨z,xz,yz⟩
  have bigger : G.IsClique (↑(insert z K) : Set V) := by
    rw [coe_insert]
    exact hk.1.1.insert (fun w hw _ => (pair w hw).elim (fun h => h ▸ xz.symm) (fun h => h ▸ yz.symm))
  exact (pair z (hk.1.2 bigger (subset_insert _ _) (mem_insert_self _ _))).elim xz.ne.symm yz.ne.symm

/-- Delete one endpoint of every sampled bare edge. Each edge in the list
is oriented once; either orientation is valid. -/
theorem delete_bare (G : SimpleGraph V) (S : Finset V) (E : Finset (V × V))
    (tri : ∀ {x y z}, x ∈ S → y ∈ S → z ∈ S → G.Adj x y → G.Adj x z → ¬ G.Adj y z)
    (lists : ∀ x y, Bare G x y → (x,y) ∈ E ∨ (y,x) ∈ E) :
    S.card ≤ n-G.cliqueTransversalNumber + (E.filter (fun e => e.1 ∈ S ∧ e.2 ∈ S)).card := by
  classical
  let edges := E.filter (fun e => e.1 ∈ S ∧ e.2 ∈ S)
  let D := edges.image Prod.fst
  let A := S \ D
  have sub {v} (h : v ∈ A) : v ∈ S := (mem_sdiff.mp h).1
  have blocked {x y} (hx : x ∈ A) (hy : y ∈ A) : (x,y) ∉ E := fun e =>
    (mem_sdiff.mp hx).2 (mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨e,sub hx,sub hy⟩,rfl⟩)
  have hit := free_if_clean G A (fun hx hy hz => tri (sub hx) (sub hy) (sub hz)) (fun hx hy bare =>
    (lists _ _ bare).elim (blocked hx hy) (blocked hy hx))
  have upper := Nat.sInf_le (show Aᶜ.card ∈ {k | ∃ U, G.IsCliqueTransversal U ∧ U.card = k}
    from ⟨Aᶜ,hit,rfl⟩)
  change G.cliqueTransversalNumber ≤ Aᶜ.card at upper
  rw [card_compl,Fintype.card_fin] at upper
  have within := card_le_univ A
  rw [Fintype.card_fin] at within
  have rem : S.card ≤ A.card + D.card := card_le_card_sdiff_add_card
  have loss : D.card ≤ edges.card := card_image_le
  change S.card ≤ n-G.cliqueTransversalNumber + edges.card
  omega

/-- The finite, nonuniform marginal bound, with denominators cleared.
The rightmost sum uses products of the single-vertex survival counts. -/
theorem marginal_bound [Fintype Q] (G : SimpleGraph V) (P : (V → Q) → V → Prop)
    (locality : ∀ x a b, (∀ z, support G x z → a z = b z) → (P a x ↔ P b x))
    (tri : ∀ a x y z, P a x → P a y → P a z → G.Adj x y → G.Adj x z → ¬ G.Adj y z)
    (E : Finset (V × V)) (bare : ∀ e ∈ E, Bare G e.1 e.2)
    (lists : ∀ x y, Bare G x y → (x,y) ∈ E ∨ (y,x) ∈ E) :
    let N := Fintype.card (V → Q)
    let count := fun x => Fintype.card {a : V → Q // P a x}
    N * (∑ x, count x) ≤ N * N * (n-G.cliqueTransversalNumber) +
      ∑ e ∈ E, count e.1 * count e.2 := by
  classical
  intro N count
  let S (a : V → Q) := univ.filter (P a)
  let live (a : V → Q) := E.filter (fun e => e.1 ∈ S a ∧ e.2 ∈ S a)
  have one (a : V → Q) : (S a).card ≤ n-G.cliqueTransversalNumber + (live a).card := by
    apply delete_bare G (S a) E _ lists
    exact fun hx hy hz => tri a _ _ _ (mem_filter.mp hx).2 (mem_filter.mp hy).2 (mem_filter.mp hz).2
  have left : (∑ a, (S a).card) = ∑ x, count x := by
    simp only [S,count,Fintype.card_subtype,card_filter]
    rw [sum_comm]
  have right : (∑ a, (live a).card) = ∑ e ∈ E, Fintype.card {a : V → Q // P a e.1 ∧ P a e.2} := by
    simp only [live,S,mem_filter,mem_univ,true_and,Fintype.card_subtype,card_filter]
    rw [sum_comm]
  have sum := sum_le_sum (s := (univ : Finset (V → Q))) (fun a _ => one a)
  rw [left,sum_add_distrib,right] at sum
  have h : (∑ x, count x) ≤ N*(n-G.cliqueTransversalNumber) +
      ∑ e ∈ E, Fintype.card {a : V → Q // P a e.1 ∧ P a e.2} := by simpa [N] using sum
  have out := Nat.mul_le_mul_left N h
  have factor : N * (∑ e ∈ E, Fintype.card {a : V → Q // P a e.1 ∧ P a e.2}) =
      ∑ e ∈ E, count e.1 * count e.2 := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro e he
    rw [Nat.mul_comm]
    exact local_counts G P locality (bare e he)
  rw [Nat.mul_add,← Nat.mul_assoc,factor] at out
  exact out


/-- Priority sampling, with ties treated as earlier. An injective order
gives the usual last-vertex rule; the safety proof allows ties. -/
def priority [LinearOrder Q] (G : SimpleGraph V) (a : V → Q) (x : V) : Prop :=
  ¬ ∃ y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ a y ≤ a x ∧ a z ≤ a x

theorem priority_local [LinearOrder Q] (G : SimpleGraph V) (x : V) {a b : V → Q}
    (same : ∀ z, support G x z → a z = b z) : priority G a x ↔ priority G b x := by
  have one {c d : V → Q} (agree : ∀ z, support G x z → c z = d z)
      (h : priority G c x) : priority G d x := by
    rintro ⟨y,z,xy,xz,yz,oy,oz⟩
    apply h ⟨y,z,xy,xz,yz,?_,?_⟩
    · rwa [agree y (Or.inr ⟨z,xy,xz,yz⟩),agree x (Or.inl rfl)]
    · rwa [agree z (Or.inr ⟨y,xz,xy,yz.symm⟩),agree x (Or.inl rfl)]
  exact ⟨one same,one (fun z hz => (same z hz).symm)⟩

theorem priority_no_triangle [LinearOrder Q] (G : SimpleGraph V) (a : V → Q)
    {x y z : V} (hx : priority G a x) (hy : priority G a y) (hz : priority G a z)
    (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) : False := by
  rcases le_total (a x) (a y) with h|h
  · rcases le_total (a z) (a y) with l|l
    · exact hy ⟨x,z,xy.symm,yz,xz,h,l⟩
    · exact hz ⟨x,y,xz.symm,yz.symm,xy,h.trans l,l⟩
  · rcases le_total (a z) (a x) with l|l
    · exact hx ⟨y,z,xy,xz,yz,h,l⟩
    · exact hz ⟨x,y,xz.symm,yz.symm,xy,l,h.trans l⟩

/-- Exactly the two possible mixed obstructions when one outside vertex
is added to an open neighborhood in a four-clique-free graph. -/
structure Eligible (G : SimpleGraph V) (v x : V) : Prop where
  outside : ¬ G.Adj v x
  edge : ∀ y, G.Adj v y → ¬ Bare G x y
  triangle : ∀ y z, G.Adj v y → G.Adj v z → G.Adj x y → G.Adj x z → ¬ G.Adj y z

theorem extend_neighborhood (G : SimpleGraph V) (h4 : G.CliqueFree 4) (v : V)
    (S : Finset V) (good : ∀ x ∈ S, Eligible G v x) (ind : G.IsIndepSet (S : Set V)) :
    G.cliqueTransversalNumber ≤ n - (G.degree v + S.card) := by
  classical
  let N := G.neighborFinset v
  have nb {x : V} (h : x ∈ N) : G.Adj v x := (G.mem_neighborFinset _ _).mp h
  have same {x y : V} (hx : x ∈ S) (hy : y ∈ S) (xy : G.Adj x y) : False := ind hx hy xy.ne xy
  have sep : Disjoint N S := disjoint_left.mpr (fun x hx hs => (good x hs).outside (nb hx))
  have link {x y z : V} (hx : x ∈ N) (hy : y ∈ N) (hz : z ∈ N)
      (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) : False := by
    have t := is3Clique_triple_iff.mpr ⟨xy,xz,yz⟩
    apply h4 _ (t.insert (a := v) ?_)
    intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl
    · exact nb hx
    · exact nb hy
    · exact nb hz
  have hit : G.IsCliqueTransversal (N ∪ S)ᶜ := by
    apply free_if_clean
    · intro x y z hx hy hz xy xz yz
      rcases mem_union.mp hx with a|a <;> rcases mem_union.mp hy with b|b <;> rcases mem_union.mp hz with c|c
      · exact link a b c xy xz yz
      · exact (good _ c).triangle _ _ (nb a) (nb b) xz.symm yz.symm xy
      · exact (good _ b).triangle _ _ (nb a) (nb c) xy.symm yz xz
      · exact same b c yz
      · exact (good _ a).triangle _ _ (nb b) (nb c) xy xz yz
      · exact same a c xz
      · exact same a b xy
      · exact same a b xy
    · intro x y hx hy e
      rcases mem_union.mp hx with a|a <;> rcases mem_union.mp hy with b|b
      · exact e.2 ⟨v,(nb a).symm,(nb b).symm⟩
      · exact (good _ b).edge _ (nb a) ⟨e.1.symm,fun ⟨w,yw,xw⟩ => e.2 ⟨w,xw,yw⟩⟩
      · exact (good _ a).edge _ (nb b) e
      · exact same a b e.1
  have bound := Nat.sInf_le (show (N ∪ S)ᶜ.card ∈ {k | ∃ U, G.IsCliqueTransversal U ∧ U.card = k}
    from ⟨_,hit,rfl⟩)
  change G.cliqueTransversalNumber ≤ (N ∪ S)ᶜ.card at bound
  rw [card_compl,card_union_of_disjoint sep,Fintype.card_fin] at bound
  simpa only [N,card_neighborFinset_eq_degree] using bound

end Erdos151.LocalSampling
