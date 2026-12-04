import FormalConjectures.ErdosProblems.«151»

/-! Simultaneous recoloring of triangle edges in a four-clique-free graph. -/
namespace Erdos151.TriangleRepair
open Finset SimpleGraph
open scoped Classical

variable {V : Type*}

private theorem no_triangle {F : SimpleGraph V} (h : F.CliqueFree 3) {x y z : V}
    (xy : F.Adj x y) (xz : F.Adj x z) (yz : F.Adj y z) : False :=
  h _ (is3Clique_triple_iff.mpr ⟨xy,xz,yz⟩)

private theorem common_independent {G : SimpleGraph V} (h4 : G.CliqueFree 4)
    {u v x y : V} (uv : G.Adj u v) (ux : G.Adj u x) (vx : G.Adj v x)
    (uy : G.Adj u y) (vy : G.Adj v y) : ¬ G.Adj x y := by
  intro xy
  have tri : G.IsNClique 3 {v,x,y} := is3Clique_triple_iff.mpr ⟨vx,vy,xy⟩
  apply h4 _ (tri.insert (a := u) ?_)
  intro z hz
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl | rfl <;> assumption

def Selected (P : V → V → Prop) (x y : V) := P x y ∨ P y x

/-- One arrow per source. Its target sees every other residual neighbor of
the source in the host. The arrows collectively meet every residual triangle. -/
structure Plan (G R : SimpleGraph V) (P : V → V → Prop) : Prop where
  old : ∀ {x y}, P x y → R.Adj x y
  unique : ∀ {x y z}, P x y → P x z → y = z
  acyclic3 : ∀ {x y z}, P x y → P y z → ¬ P z x
  dominate : ∀ {x y z}, P x y → R.Adj x z → z ≠ y → G.Adj y z
  hit : ∀ {x y z}, R.Adj x y → R.Adj x z → R.Adj y z →
    Selected P x y ∨ Selected P x z ∨ Selected P y z

/-- If x points at y, send its original blue edge xw to red whenever yw
is a host edge. The direction records which endpoint initiated the change. -/
def Move (G B : SimpleGraph V) (P : V → V → Prop) (x w : V) :=
  B.Adj x w ∧ ∃ y, P x y ∧ G.Adj y w

private def blue (G B R : SimpleGraph V) (P : V → V → Prop) (p : Plan G R P) : SimpleGraph V where
  Adj x y := Selected P x y ∨ (B.Adj x y ∧ ¬ Move G B P x y ∧ ¬ Move G B P y x)
  symm := ⟨fun _ _ h => h.elim (fun e => Or.inl e.symm)
                       (fun e => Or.inr ⟨e.1.symm,e.2.2,e.2.1⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun e => e.elim (fun a => (p.old a).ne rfl)
    (fun a => (p.old a).ne rfl)) (fun e => e.1.ne rfl)⟩

private def red (G B R : SimpleGraph V) (P : V → V → Prop) : SimpleGraph V where
  Adj x y := (R.Adj x y ∧ ¬ Selected P x y) ∨ Move G B P x y ∨ Move G B P y x
  symm := ⟨fun _ _ h => h.elim (fun e => Or.inl ⟨e.1.symm,fun s => e.2 s.symm⟩)
                       (fun e => Or.inr e.symm)⟩
  loopless := ⟨fun _ h => h.elim (fun e => e.1.ne rfl)
                         (fun e => e.elim (fun a => a.1.ne rfl) (fun a => a.1.ne rfl))⟩

/-- Each returned graph is triangle-free, and their union is the host. -/
theorem recolor (G B R : SimpleGraph V) (h4 : G.CliqueFree 4) (hB : B.CliqueFree 3)
    (cover : B ⊔ R = G) (P : V → V → Prop) (p : Plan G R P) :
    ∃ Q D : SimpleGraph V, Q.CliqueFree 3 ∧ D.CliqueFree 3 ∧ Q ⊔ D = G := by
  let Q := blue G B R P p
  let D := red G B R P
  have bg : B ≤ G := cover ▸ le_sup_left
  have rg : R ≤ G := cover ▸ le_sup_right
  have qg : Q ≤ G := by
    intro x y e
    rcases e with (h|h) | h
    · exact rg (p.old h)
    · exact rg (p.old h).symm
    · exact bg h.1
  have dg : D ≤ G := by
    intro x y e
    rcases e with h | h | h
    · exact rg h.1
    · exact bg h.1
    · exact bg h.1.symm
  -- In a blue triangle a selected arrow forces an incoming selected arrow.
  have backQ {x y z} (a : P x y) (e : Q.Adj x z) (yz : G.Adj y z) : P z x := by
    rcases e with (h|h) | h
    · exact False.elim (yz.ne (p.unique a h))
    · exact h
    · exact False.elim (h.2.1 ⟨h.1,y,a,yz⟩)
  have badQ {x y z} (a : P x y) (xy : Q.Adj x y) (xz : Q.Adj x z) (yz : Q.Adj y z) : False := by
    have zx := backQ a xz (qg yz)
    have yz' := backQ zx yz.symm (qg xy)
    exact p.acyclic3 a yz' zx
  have plainQ {x y z} (xy : Q.Adj x y) (xz : Q.Adj x z) (yz : Q.Adj y z) : B.Adj x y := by
    rcases xy with (h|h) | h
    · exact False.elim (badQ h (Or.inl (Or.inl h)) xz yz)
    · exact False.elim (badQ h (Or.inl (Or.inl h)) yz xz)
    · exact h.1
  -- In a red triangle an outgoing moved edge similarly forces an incoming
  -- move. Two eligible neighbors of its source cannot be adjacent in G.
  have backD {x y z} (a : Move G B P x y) (e : D.Adj x z) (yz : G.Adj y z) : Move G B P z x := by
    obtain ⟨xy,t,xt,ty⟩ := a
    have kill (xz : G.Adj x z) (tz : G.Adj t z) :=
      common_independent h4 (rg (p.old xt)) (bg xy) ty xz tz yz
    rcases e with h | h | h
    · exact False.elim (kill (rg h.1) (p.dominate xt h.1 (fun eq => h.2 (Or.inl (eq ▸ xt)))))
    · obtain ⟨xz,s,xs,sz⟩ := h
      exact False.elim (kill (bg xz) (p.unique xt xs ▸ sz))
    · exact h
  have badD {x y z} (a : Move G B P x y) (xy : D.Adj x y) (xz : D.Adj x z) (yz : D.Adj y z) : False := by
    have zx := backD a xz (dg yz)
    have yz' := backD zx yz.symm (dg xy)
    exact no_triangle hB a.1 zx.1.symm yz'.1
  have plainD {x y z} (xy : D.Adj x y) (xz : D.Adj x z) (yz : D.Adj y z) :
      R.Adj x y ∧ ¬ Selected P x y := by
    rcases xy with h | h | h
    · exact h
    · exact False.elim (badD h (Or.inr (Or.inl h)) xz yz)
    · exact False.elim (badD h (Or.inr (Or.inl h)) yz xz)
  refine ⟨Q,D,?_,?_,le_antisymm (sup_le qg dg) ?_⟩
  · intro K hk
    obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := is3Clique_iff.mp hk
    exact no_triangle hB (plainQ xy xz yz) (plainQ xz xy yz.symm) (plainQ yz xy.symm xz.symm)
  · intro K hk
    obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := is3Clique_iff.mp hk
    have a := plainD xy xz yz
    have b := plainD xz xy yz.symm
    have c := plainD yz xy.symm xz.symm
    exact (p.hit a.1 b.1 c.1).elim a.2 (fun h => h.elim b.2 c.2)
  · intro x y h
    have br : B.Adj x y ∨ R.Adj x y := by rwa [← cover] at h
    rcases br with b | r
    · by_cases f : Move G B P x y
      · exact Or.inr (Or.inr (Or.inl f))
      by_cases g : Move G B P y x
      · exact Or.inr (Or.inr (Or.inr g))
      exact Or.inl (Or.inr ⟨b,f,g⟩)
    · by_cases f : Selected P x y
      · exact Or.inl (Or.inl f)
      exact Or.inr (Or.inl ⟨r,f⟩)

variable {n : ℕ}
local notation "Fv" => Fin n

private theorem neighbors_two {R : SimpleGraph Fv} {x y z : Fv} (d : R.degree x ≤ 2)
    (xy : R.Adj x y) (xz : R.Adj x z) (ne : y ≠ z) {w} (xw : R.Adj x w) : w = y ∨ w = z := by
  by_contra! h
  have sub : {w,y,z} ⊆ R.neighborFinset x := by
    simp only [insert_subset_iff, singleton_subset_iff, mem_neighborFinset]
    exact ⟨xw,xy,xz⟩
  have c := card_le_card sub
  simp [h.1,h.2,ne] at c
  omega

/-- A residual triangle only needs one vertex of residual degree at most two.
The same criterion applies to arbitrarily many overlapping triangles. -/
theorem split_of_low_corner (G B R : SimpleGraph Fv) (h4 : G.CliqueFree 4) (hB : B.CliqueFree 3)
    (cover : B ⊔ R = G) (low : ∀ x y z, R.Adj x y → R.Adj x z → R.Adj y z →
      R.degree x ≤ 2 ∨ R.degree y ≤ 2 ∨ R.degree z ≤ 2) :
    ∃ Q D : SimpleGraph Fv, Q.CliqueFree 3 ∧ D.CliqueFree 3 ∧ Q ⊔ D = G := by
  let P := fun x y => R.Adj x y ∧ (∀ w, R.Adj x w → y ≤ w) ∧
    ∀ w, R.Adj x w → w ≠ y → G.Adj y w
  have rg : R ≤ G := cover ▸ le_sup_right
  have pick {x y z} (d : R.degree x ≤ 2) (xy : R.Adj x y) (xz : R.Adj x z) (yz : R.Adj y z) :
      P x y ∨ P x z := by
    have atMin {u v} (xu : R.Adj x u) (xv : R.Adj x v) (uv : R.Adj u v) (le : u ≤ v) : P x u := by
      refine ⟨xu,?_,?_⟩
      · intro w xw
        exact (neighbors_two d xu xv uv.ne xw).elim (fun e => e ▸ le_rfl) (fun e => e ▸ le)
      · intro w xw neq
        exact ((neighbors_two d xu xv uv.ne xw).resolve_left neq) ▸ rg uv
    exact (le_total y z).elim (fun e => Or.inl (atMin xy xz yz e))
                              (fun e => Or.inr (atMin xz xy yz.symm e))
  apply recolor G B R h4 hB cover P
  constructor
  · exact fun e => e.1
  · exact fun a b => le_antisymm (a.2.1 _ b.1) (b.2.1 _ a.1)
  · intro x y z a b c
    have yx := a.2.1 _ c.1.symm
    have zy := b.2.1 _ a.1.symm
    have xz := c.2.1 _ b.1.symm
    exact a.1.ne (le_antisymm xz (le_trans yx zy))
  · exact fun a e ne => a.2.2 _ e ne
  · intro x y z xy xz yz
    rcases low x y z xy xz yz with d|d|d
    · exact (pick d xy xz yz).elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl (Or.inl h)))
    · exact (pick d xy.symm yz xz).elim (fun h => Or.inl (Or.inr h)) (fun h => Or.inr (Or.inr (Or.inl h)))
    · exact (pick d xz.symm yz.symm xy).elim (fun h => Or.inr (Or.inl (Or.inr h))) (fun h => Or.inr (Or.inr (Or.inr h)))

/-- An edge is bare if it belongs to no triangle of the host. -/
def Bare (G : SimpleGraph Fv) (x y : Fv) :=
  G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z

private theorem bare_symm {G : SimpleGraph Fv} {x y : Fv} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨z,h1,h2⟩ => h.2 ⟨z,h2,h1⟩⟩

/-- A set avoiding all triangles and all bare edges contains no maximal nontrivial clique. -/
theorem free_of_avoidance (G : SimpleGraph Fv) (I : Finset Fv)
    (tri : ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I, G.Adj x y → G.Adj x z → ¬ G.Adj y z)
    (edges : ∀ x ∈ I, ∀ y ∈ I, ¬ Bare G x y) : G.IsCliqueTransversal Iᶜ := by
  intro K hk
  by_contra! h
  have sub {x} (hx : x ∈ K) : x ∈ I := by simpa using h x hx
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp hk.2
  have e := hk.1.1 hx hy xy
  have pair (w : Fv) (hw : w ∈ K) : w = x ∨ w = y := by
    by_contra! hn
    exact tri x (sub hx) y (sub hy) w (sub hw) e
      (hk.1.1 hx hw hn.1.symm) (hk.1.1 hy hw hn.2.symm)
  apply edges x (sub hx) y (sub hy)
  refine ⟨e, ?_⟩
  rintro ⟨z,xz,yz⟩
  have hc : G.IsClique (↑(insert z K) : Set Fv) := by
    rw [coe_insert]
    exact hk.1.1.insert (fun w hw _ => (pair w hw).elim (fun eq => eq ▸ xz.symm) (fun eq => eq ▸ yz.symm))
  exact (pair z (hk.1.2 hc (subset_insert _ _) (mem_insert_self _ _))).elim xz.ne.symm yz.ne.symm

private theorem neighbor_bound (G : SimpleGraph Fv) (v : Fv) :
    cliqueTransversalNumber G ≤ n - G.degree v := by
  let N := G.neighborFinset v
  have hit : G.IsCliqueTransversal Nᶜ := by
    intro K hk
    by_contra! hn
    have extend (w : Fv) (hw : w ∈ K) : G.Adj v w := by
      have : w ∈ N := by simpa using hn w hw
      exact (G.mem_neighborFinset _ _).mp this
    have hc : G.IsClique (↑(insert v K) : Set Fv) := by
      rw [coe_insert]
      exact hk.1.1.insert (fun w hw _ => extend w hw)
    exact G.irrefl (extend v (hk.1.2 hc (subset_insert _ _) (mem_insert_self _ _)))
  exact Nat.sInf_le ⟨Nᶜ,hit,by rw [card_compl,Fintype.card_fin]; rfl⟩

/-- Both colors being triangle-free suffices. Add all bare edges to the
comparison graph and take its Ramsey-guaranteed independent set. -/
theorem bound_of_split (G Q D : SimpleGraph Fv) (hq : Q.CliqueFree 3) (hd : D.CliqueFree 3)
    (cover : Q ⊔ D = G) : G.cliqueTransversalNumber ≤ n - H n := by
  let F : SimpleGraph Fv := {
    Adj := fun x y => Q.Adj x y ∨ Bare G x y
    symm := ⟨fun _ _ h => h.elim (fun e => Or.inl e.symm) (fun e => Or.inr (bare_symm e))⟩
    loopless := ⟨fun _ h => h.elim (fun e => e.ne rfl) (fun e => e.1.ne rfl)⟩ }
  have qg : Q ≤ G := cover ▸ le_sup_left
  have fg : F ≤ G := fun _ _ e => e.elim (fun a => qg a) (fun a => a.1)
  have triF : F.CliqueFree 3 := by
    intro K hK
    obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := is3Clique_iff.mp hK
    have old {a b c : Fv} (ab : F.Adj a b) (ac : F.Adj a c) (bc : F.Adj b c) : Q.Adj a b :=
      ab.elim id (fun e => False.elim (e.2 ⟨c,fg ac,fg bc⟩))
    exact no_triangle hq (old xy xz yz) (old xz xy yz.symm) (old yz xy.symm xz.symm)
  have zero : 0 ∈ {k | ∀ L : SimpleGraph Fv, L.CliqueFree 3 → ∃ t, L.IsNIndepSet k t} :=
    fun _ _ => ⟨∅, by simp [isNIndepSet_iff]⟩
  have att : H n ∈ {k | ∀ L : SimpleGraph Fv, L.CliqueFree 3 → ∃ t, L.IsNIndepSet k t} :=
    Nat.sSup_mem ⟨0,zero⟩ ⟨n, fun k hk => by
      obtain ⟨t,ht⟩ := hk F triF
      simpa [ht.card_eq] using t.card_le_univ⟩
  obtain ⟨I,hi⟩ := att F triF
  have onlyD {x y : Fv} (hx : x ∈ I) (hy : y ∈ I) (xy : G.Adj x y) : D.Adj x y := by
    have h : Q.Adj x y ∨ D.Adj x y := by rwa [← cover] at xy
    exact h.resolve_left (fun e => hi.isIndepSet hx hy xy.ne (Or.inl e))
  have hit : G.IsCliqueTransversal Iᶜ := by
    apply free_of_avoidance
    · intro x hx y hy z hz xy xz yz
      exact no_triangle hd (onlyD hx hy xy) (onlyD hx hz xz) (onlyD hy hz yz)
    · intro x hx y hy e
      exact hi.isIndepSet hx hy e.1.ne (Or.inr e)
  exact Nat.sInf_le ⟨Iᶜ,hit,by rw [card_compl,Fintype.card_fin,hi.card_eq]⟩

/-- The all-order Erdős bound with a deficit of three, checked only on
triangles consisting entirely of missing edges. -/
theorem bound_of_three (G B : SimpleGraph Fv) (h4 : G.CliqueFree 4) (sub : B ≤ G)
    (ht : B.CliqueFree 3) (safe : ∀ x y z, (G \ B).Adj x y → (G \ B).Adj x z → (G \ B).Adj y z →
      H n ≤ B.degree x + 3 ∨ H n ≤ B.degree y + 3 ∨ H n ≤ B.degree z + 3) :
    G.cliqueTransversalNumber ≤ n - H n := by
  by_cases high : ∃ x, H n ≤ G.degree x
  · obtain ⟨x,hx⟩ := high
    exact (neighbor_bound G x).trans (Nat.sub_le_sub_left hx n)
  push Not at high
  have cover : B ⊔ (G \ B) = G := by
    ext x y
    simp only [sup_adj,sdiff_adj]
    exact ⟨fun h => h.elim (fun e => sub e) And.left,fun e => by tauto⟩
  have small {x : Fv} (hx : H n ≤ B.degree x + 3) : (G \ B).degree x ≤ 2 := by
    have inc : B.neighborFinset x ⊆ G.neighborFinset x :=
      fun w hw => (G.mem_neighborFinset _ _).mpr (sub ((B.mem_neighborFinset _ _).mp hw))
    rw [← card_neighborFinset_eq_degree,neighborFinset_sdiff,card_sdiff_of_subset inc]
    simp only [card_neighborFinset_eq_degree]
    have := high x
    omega
  obtain ⟨Q,D,hq,hd,eq⟩ := split_of_low_corner G B (G \ B) h4 ht cover (by
    intro x y z xy xz yz
    rcases safe x y z xy xz yz with h | h | h
    · left; convert small h using 2
    · right; left; convert small h using 2
    · right; right; convert small h using 2)
  exact bound_of_split G Q D hq hd eq

end Erdos151.TriangleRepair
