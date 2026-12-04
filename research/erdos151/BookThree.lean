import FormalConjectures.ErdosProblems.«151»

/-! Transfer from triangle-free 3-configurations to the bounded-book case
of Erdős 151. The external blocking-set theorem is an explicit hypothesis. -/
namespace Erdos151.BookThree
open Finset SimpleGraph
open scoped Classical
noncomputable section

/-- The collinearity graph of a partial triangle-free triple configuration:
every adjacent pair has a unique common neighbor. -/
def Thin {P : Type} (R : SimpleGraph P) : Prop :=
  ∀ ⦃x y⦄, R.Adj x y → ∃! z, R.Adj x z ∧ R.Adj y z

def Split {P : Type} (R : SimpleGraph P) : Prop :=
  ∃ c : P → Bool, ∀ ⦃x y z⦄, R.Adj x y → R.Adj x z → R.Adj y z →
    ¬ (c x = c y ∧ c x = c z)

/-- Corollary 6.2 of Choi, Kwon and Park, expressed in the point graph.
The configuration lines are the graph triangles. -/
def BlockingTheorem : Prop :=
  ∀ (P : Type) [Fintype P] (R : SimpleGraph P), Thin R →
    (∀ p, R.degree p = 6) → Split R

variable {P : Type} [Fintype P]

/-- Copy all old lines into three layers. Add a vertical line only at
points which still have room. -/
def lift (R : SimpleGraph P) : SimpleGraph (P × Fin 3) where
  Adj a b := (a.2 = b.2 ∧ R.Adj a.1 b.1) ∨
    (a.1 = b.1 ∧ R.degree a.1 < 6 ∧ a.2 ≠ b.2)
  symm := ⟨by
    rintro a b (h|h)
    · exact Or.inl ⟨h.1.symm,h.2.symm⟩
    · exact Or.inr ⟨h.1.symm,h.1 ▸ h.2.1,h.2.2.symm⟩⟩
  loopless := ⟨by simp⟩

private theorem horiz {R : SimpleGraph P} {a b t : P} {i j : Fin 3}
    (ab : R.Adj a b) (h : (lift R).Adj (a,i) (t,j))
    (k : (lift R).Adj (b,i) (t,j)) : i = j ∧ R.Adj a t ∧ R.Adj b t := by
  change (_ ∧ _) ∨ (_ ∧ _ ∧ _) at h k
  rcases h with h|h <;> rcases k with k|k <;> simp_all

private theorem vert {R : SimpleGraph P} {a t : P} {i j k : Fin 3}
    (ij : i ≠ j) (h : (lift R).Adj (a,i) (t,k))
    (g : (lift R).Adj (a,j) (t,k)) : a = t ∧ i ≠ k ∧ j ≠ k := by
  change (_ ∧ _) ∨ (_ ∧ _ ∧ _) at h g
  rcases h with h|h <;> rcases g with g|g <;> simp_all

theorem lift_thin {R : SimpleGraph P} (thin : Thin R) : Thin (lift R) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ (⟨rfl,ab⟩ | ⟨rfl,cap,ij⟩)
  · obtain ⟨z,hz,uniq⟩ := thin ab
    refine ⟨(z,i), ⟨Or.inl ⟨rfl,hz.1⟩, Or.inl ⟨rfl,hz.2⟩⟩, ?_⟩
    rintro ⟨t,k⟩ ⟨h,g⟩
    obtain ⟨rfl,at',bt⟩ := horiz ab h g
    exact Prod.ext (uniq t ⟨at',bt⟩) rfl
  · have unique (i j : Fin 3) (h : i ≠ j) : ∃! k : Fin 3, i ≠ k ∧ j ≠ k := by
      have ex : ∀ a b : Fin 3, a ≠ b → ∃ c : Fin 3, a ≠ c ∧ b ≠ c ∧
          ∀ d : Fin 3, a ≠ d → b ≠ d → d = c := by decide
      obtain ⟨c,ac,bc,hc⟩ := ex i j h
      exact ⟨c,⟨ac,bc⟩,fun d hd => hc d hd.1 hd.2⟩
    obtain ⟨k,hk,uniq⟩ := unique i j ij
    refine ⟨(a,k), ⟨Or.inr ⟨rfl,cap,hk.1⟩, Or.inr ⟨rfl,cap,hk.2⟩⟩, ?_⟩
    rintro ⟨t,l⟩ ⟨h,g⟩
    obtain ⟨rfl,il,jl⟩ := vert ij h g
    exact Prod.ext rfl (uniq l ⟨il,jl⟩)

theorem lift_degree (R : SimpleGraph P) (a : P) (i : Fin 3) :
    (lift R).degree (a,i) = if R.degree a < 6 then R.degree a + 2 else R.degree a := by
  classical
  let A := (R.neighborFinset a) ×ˢ ({i} : Finset (Fin 3))
  let B := ({a} : Finset P) ×ˢ (univ.erase i)
  have sep : Disjoint A B := by
    rw [Finset.disjoint_left]
    rintro ⟨b,j⟩ h g
    simp only [A,B,mem_product,mem_neighborFinset,mem_singleton,mem_erase,mem_univ,and_true] at h g
    exact h.1.ne g.1.symm
  by_cases cap : R.degree a < 6
  · have eq : (lift R).neighborFinset (a,i) = A ∪ B := by
      ext ⟨b,j⟩
      rw [mem_neighborFinset]
      simp only [A,B,mem_union,mem_product,mem_neighborFinset,mem_singleton,mem_erase,mem_univ,and_true]
      change (i = j ∧ R.Adj a b ∨ a = b ∧ R.degree a < 6 ∧ i ≠ j) ↔ _
      grind
    rw [← card_neighborFinset_eq_degree,eq,card_union_of_disjoint sep,if_pos cap]
    simp [A,B,card_erase_of_mem]
  · have eq : (lift R).neighborFinset (a,i) = A := by
      ext ⟨b,j⟩
      rw [mem_neighborFinset]
      simp only [A,mem_product,mem_neighborFinset,mem_singleton]
      change (i = j ∧ R.Adj a b ∨ a = b ∧ R.degree a < 6 ∧ i ≠ j) ↔ _
      grind
    rw [← card_neighborFinset_eq_degree,eq,if_neg cap]
    simp [A]

theorem restrict_split {R : SimpleGraph P} (s : Split (lift R)) : Split R := by
  obtain ⟨c,h⟩ := s
  exact ⟨fun x => c (x,0), fun _ _ _ a b d =>
    h (Or.inl ⟨rfl,a⟩) (Or.inl ⟨rfl,b⟩) (Or.inl ⟨rfl,d⟩)⟩

theorem complete_split (ckp : BlockingTheorem) (R : SimpleGraph P) (h : Thin R)
    (even : ∀ x, ∃ k ≤ 3, R.degree x = 2*k) : Split R := by
  apply restrict_split
  apply restrict_split
  apply restrict_split
  apply ckp _ _ (lift_thin (lift_thin (lift_thin h)))
  rintro ⟨⟨⟨x,i⟩,j⟩,k⟩
  obtain ⟨d,hd,eq⟩ := even x
  simp only [lift_degree,eq]
  split_ifs <;> omega

variable {n : ℕ}
local notation "V" => Fin n

/-- Two host edges are collinear when they belong to a common host triangle. -/
def pointGraph (G : SimpleGraph V) : SimpleGraph (Sym2 V) where
  Adj e f := ∃ a b c : V, e = s(a,b) ∧ f = s(a,c) ∧
    G.Adj a b ∧ G.Adj a c ∧ G.Adj b c
  symm := ⟨by
    rintro e f ⟨a,b,c,h,k,ab,ac,bc⟩
    exact ⟨a,c,b,k,h,ac,ab,bc.symm⟩⟩
  loopless := ⟨by
    rintro e ⟨a,b,c,rfl,h,ab,ac,bc⟩
    have := Sym2.eq_iff.mp h
    grind [bc.ne]⟩

private theorem at_pair {G : SimpleGraph V} {a b : V} {q : Sym2 V} :
    (pointGraph G).Adj s(a,b) q ↔ G.Adj a b ∧ ∃ t, G.Adj a t ∧ G.Adj b t ∧
      (q = s(a,t) ∨ q = s(b,t)) := by
  constructor
  · rintro ⟨x,y,t,h,k,xy,xt,yt⟩
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨xy,t,xt,yt,Or.inl k⟩
    · exact ⟨xy.symm,t,yt,xt,Or.inr k⟩
  · rintro ⟨ab,t,at',bt,h|h⟩
    · exact ⟨a,b,t,rfl,h,ab,at',bt⟩
    · exact ⟨b,a,t,Sym2.eq_swap,h,ab.symm,bt,at'⟩

private theorem no_four {G : SimpleGraph V} (h : G.CliqueFree 4) {a b c d : V}
    (ab : G.Adj a b) (ac : G.Adj a c) (ad : G.Adj a d)
    (bc : G.Adj b c) (bd : G.Adj b d) (cd : G.Adj c d) : False := by
  have tri : G.IsNClique 3 {b,c,d} := is3Clique_triple_iff.mpr ⟨bc,bd,cd⟩
  apply h _ (tri.insert (a := a) ?_)
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

theorem host_thin (G : SimpleGraph V) (h4 : G.CliqueFree 4) : Thin (pointGraph G) := by
  rintro e f ⟨a,b,c,rfl,rfl,ab,ac,bc⟩
  refine ⟨s(b,c),⟨at_pair.mpr ⟨ab,c,ac,bc,Or.inr rfl⟩,
    at_pair.mpr ⟨ac,b,ab,bc.symm,Or.inr Sym2.eq_swap⟩⟩,?_⟩
  rintro q ⟨h,k⟩
  obtain ⟨_,x,ax,bx,hx⟩ := at_pair.mp h
  obtain ⟨_,y,ay,cy,hy⟩ := at_pair.mp k
  have diff : x ≠ y := by
    rintro rfl
    exact no_four h4 ab ac ax bc bx cy
  rcases hx with h|h <;> rcases hy with k|k
  all_goals have eq := Sym2.eq_iff.mp (h.symm.trans k)
  all_goals grind [ab.ne,ac.ne,bc.ne,ax.ne,bx.ne,ay.ne,cy.ne]

def tips (G : SimpleGraph V) (a b : V) : Finset V :=
  univ.filter fun t => G.Adj a t ∧ G.Adj b t

theorem host_degree (G : SimpleGraph V) (a b : V) :
    (pointGraph G).degree s(a,b) = if G.Adj a b then 2*(tips G a b).card else 0 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  let T := tips G a b
  let A := T.map (Sym2.mkEmbedding a)
  let B := T.map (Sym2.mkEmbedding b)
  by_cases ab : G.Adj a b
  · have eq : (pointGraph G).neighborFinset s(a,b) = A ∪ B := by
      ext q
      simp only [mem_neighborFinset,at_pair,ab,true_and,mem_union,A,B,mem_map]
      simp [T,tips,Sym2.mkEmbedding,eq_comm, and_assoc,exists_or,and_or_left]
      rfl
    have dj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro q h k
      obtain ⟨x,hx,rfl⟩ := mem_map.mp h
      obtain ⟨y,hy,eq⟩ := mem_map.mp k
      change s(b,y) = s(a,x) at eq
      have ax : G.Adj a x ∧ G.Adj b x := by simpa [T,tips] using hx
      rcases Sym2.eq_iff.mp eq with ⟨h,_⟩|⟨h,_⟩
      · exact ab.ne h.symm
      · exact ax.2.ne h
    rw [eq,card_union_of_disjoint dj,if_pos ab]
    simp [A,B,T,two_mul]
  · have eq : (pointGraph G).neighborFinset s(a,b) = ∅ := by
      ext q; simp [at_pair,ab]
    simp [eq,ab]

/-- Every host edge lies in at most three host triangles. -/
def BookAtMostThree (G : SimpleGraph V) : Prop :=
  ∀ ⦃a b⦄, G.Adj a b → (tips G a b).card ≤ 3

theorem host_split (ckp : BlockingTheorem) (G : SimpleGraph V) (h4 : G.CliqueFree 4)
    (book : BookAtMostThree G) : Split (pointGraph G) := by
  apply complete_split ckp _ (host_thin G h4)
  rintro ⟨a,b⟩
  rw [host_degree]
  split
  next ab => exact ⟨_,book ab,rfl⟩
  next => exact ⟨0,by decide,rfl⟩

private theorem triangle_colors {G : SimpleGraph V} {c : Sym2 V → Bool}
    (split : ∀ ⦃e f q⦄, (pointGraph G).Adj e f → (pointGraph G).Adj e q →
      (pointGraph G).Adj f q → ¬ (c e = c f ∧ c e = c q))
    {a b d : V} (ab : G.Adj a b) (ad : G.Adj a d) (bd : G.Adj b d) :
    ¬ (c s(a,b) = c s(a,d) ∧ c s(a,b) = c s(b,d)) :=
  split (at_pair.mpr ⟨ab,d,ad,bd,Or.inl rfl⟩)
    (at_pair.mpr ⟨ab,d,ad,bd,Or.inr rfl⟩)
    (at_pair.mpr ⟨ad,b,ab,bd.symm,Or.inr Sym2.eq_swap⟩)

private def red (G : SimpleGraph V) (c : Sym2 V → Bool) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ (c s(a,b) = true ∨ ¬ ∃ z, G.Adj a z ∧ G.Adj b z)
  symm := ⟨by
    rintro a b ⟨ab,h|h⟩
    · exact ⟨ab.symm, Or.inl (Sym2.eq_swap (a := b) (b := a) ▸ h)⟩
    · exact ⟨ab.symm, Or.inr (fun ⟨z,bz,az⟩ => h ⟨z,az,bz⟩)⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

private theorem attained (F : SimpleGraph V) (hf : F.CliqueFree 3) :
    ∃ s, F.IsNIndepSet (H n) s := by
  have h0 : 0 ∈ {k | ∀ Q : SimpleGraph V, Q.CliqueFree 3 → ∃ t, Q.IsNIndepSet k t} :=
    fun _ _ => ⟨∅, by simp [isNIndepSet_iff]⟩
  exact (Nat.sSup_mem ⟨0,h0⟩ ⟨n, fun k hk => by
    obtain ⟨t, ht⟩ := hk F hf
    simpa [ht.card_eq] using t.card_le_univ⟩) F hf

theorem free_of_split (G : SimpleGraph V) (s : Split (pointGraph G)) :
    ∃ I : Finset V, G.IsCliqueTransversal Iᶜ ∧ H n = I.card := by
  obtain ⟨c,col⟩ := s
  let F := red G c
  have readRed {x y z : V} (h : F.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) :
      c s(x,y) = true := h.2.resolve_right (fun no => no ⟨z,xz,yz⟩)
  have tf : F.CliqueFree 3 := by
    intro t ht
    obtain ⟨a,b,d,ab,ad,bd,rfl⟩ := is3Clique_iff.mp ht
    have c1 := readRed ab ad.1 bd.1
    have c2 := readRed ad ab.1 bd.1.symm
    have c3 := readRed bd ab.1.symm ad.1.symm
    exact triangle_colors col ab.1 ad.1 bd.1 ⟨c1.trans c2.symm,c1.trans c3.symm⟩
  obtain ⟨I,hi⟩ := attained F tf
  refine ⟨I,?_,hi.card_eq.symm⟩
  intro K hk
  by_contra! h
  have sub {x} (hx : x ∈ K) : x ∈ I := by simpa using h x hx
  have no {x y : V} (hx : x ∈ K) (hy : y ∈ K) (xy : G.Adj x y) : ¬ F.Adj x y :=
    hi.isIndepSet (sub hx) (sub hy) xy.ne
  have blue {x y : V} (hx : x ∈ K) (hy : y ∈ K) (xy : G.Adj x y) :
      c s(x,y) = false := by
    cases he : c s(x,y)
    · rfl
    · exact False.elim (no hx hy xy ⟨xy,Or.inl he⟩)
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp hk.2
  have xy := hk.1.1 hx hy ne
  have pair {z : V} (hz : z ∈ K) : z = x ∨ z = y := by
    by_contra! hn
    have xz := hk.1.1 hx hz hn.1.symm
    have yz := hk.1.1 hy hz hn.2.symm
    exact triangle_colors col xy xz yz
      ⟨(blue hx hy xy).trans (blue hx hz xz).symm,(blue hx hy xy).trans (blue hy hz yz).symm⟩
  apply no hx hy xy
  refine ⟨xy,Or.inr ?_⟩
  rintro ⟨z,xz,yz⟩
  have hc : G.IsClique (↑(insert z K) : Set V) := by
    rw [coe_insert]
    exact hk.1.1.insert (fun w hw _ =>
      (pair hw).elim (fun eq => eq ▸ xz.symm) (fun eq => eq ▸ yz.symm))
  exact (pair (hk.1.2 hc (subset_insert _ _) (mem_insert_self _ _))).elim xz.ne.symm yz.ne.symm

/-- The only external mathematical input is expressed by the explicit
parameter ckp, the point-graph form of Corollary 6.2. -/
theorem erdos151_book_three (ckp : BlockingTheorem) (G : SimpleGraph V)
    (h4 : G.CliqueFree 4) (book : BookAtMostThree G) :
    G.cliqueTransversalNumber ≤ n - H n := by
  obtain ⟨I,free,size⟩ := free_of_split G (host_split ckp G h4 book)
  exact Nat.sInf_le ⟨Iᶜ,free,by rw [card_compl,Fintype.card_fin,size]⟩


/-- The structural target on the desk asks for this free set. If it fails,
some spine has at least four pages, even without the other profile assumptions. -/
theorem four_pages_of_failure (ckp : BlockingTheorem) (G : SimpleGraph V)
    (h4 : G.CliqueFree 4)
    (bad : ¬ ∃ I : Finset V, G.IsCliqueTransversal Iᶜ ∧ H n ≤ I.card) :
    ∃ a b, G.Adj a b ∧ 4 ≤ (tips G a b).card := by
  by_contra! small
  have cap : BookAtMostThree G := fun a b ab => by have := small a b ab; omega
  obtain ⟨I,free,size⟩ := free_of_split G (host_split ckp G h4 cap)
  exact bad ⟨I,free,size.le⟩

/-- The neighbors joined to the center by an edge of positive book size. -/
def supportedNeighbors (G : SimpleGraph V) (u : V) : Finset V :=
  (G.neighborFinset u).filter fun v => ∃ z, G.Adj u z ∧ G.Adj v z

theorem pages_in_link {G : SimpleGraph V} {u v : V} (uv : G.Adj u v) :
    tips G u v ⊆ supportedNeighbors G u := by
  intro x hx
  obtain ⟨ux,vx⟩ : G.Adj u x ∧ G.Adj v x := by simpa [tips] using hx
  exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr ux,v,uv,vx.symm⟩

theorem pages_independent {G : SimpleGraph V} (h4 : G.CliqueFree 4) {u v : V}
    (uv : G.Adj u v) : G.IsIndepSet (↑(tips G u v) : Set V) := by
  intro x hx y hy _ xy
  obtain ⟨ux,vx⟩ : G.Adj u x ∧ G.Adj v x := by simpa [tips] using hx
  obtain ⟨uy,vy⟩ : G.Adj u y ∧ G.Adj v y := by simpa [tips] using hy
  exact no_four h4 uv ux uy vx vy xy

/-- Combine the incidence obstruction with the minimum-order link budget.
Here k is the target independence number and g is the Ramsey gap. -/
theorem gap_of_failure (ckp : BlockingTheorem) (G : SimpleGraph V) (h4 : G.CliqueFree 4)
    (bad : ¬ ∃ I : Finset V, G.IsCliqueTransversal Iᶜ ∧ H n ≤ I.card) (k g : ℕ)
    (degree : ∀ u, G.degree u < k)
    (budget : ∀ u I, I ⊆ supportedNeighbors G u →
      G.IsIndepSet (↑I : Set V) → I.card + g ≤ G.degree u) : g + 5 ≤ k := by
  obtain ⟨u,v,uv,four⟩ := four_pages_of_failure ckp G h4 bad
  have := budget u _ (pages_in_link uv) (pages_independent h4 uv)
  have := degree u
  omega

/-- Hall's inequalities from replacing part of a maximum independent set.
At a tight four-page spine, take the page set for P and a supported link for U. -/
theorem independent_expansion (G : SimpleGraph V) (U P X : Finset V)
    (pu : P ⊆ U) (xu : X ⊆ U) (apart : Disjoint X P)
    (pi : G.IsIndepSet (↑P : Set V)) (xi : G.IsIndepSet (↑X : Set V))
    (largest : ∀ I ⊆ U, G.IsIndepSet (↑I : Set V) → I.card ≤ P.card) :
    X.card ≤ (P.filter fun p => ∃ x ∈ X, G.Adj x p).card := by
  classical
  let D := P.filter fun p => ∃ x ∈ X, G.Adj x p
  let R := P \ D
  have rp : R ⊆ P := sdiff_subset
  have dj : Disjoint X R := apart.mono_right rp
  have skip {x p} (hx : x ∈ X) (hp : p ∈ R) : ¬ G.Adj x p := by
    intro adj
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨rp hp,x,hx,adj⟩)
  have valid : G.IsIndepSet (↑(X ∪ R) : Set V) := by
    intro a ha b hb ne
    rcases mem_union.mp ha with h|h <;> rcases mem_union.mp hb with j|j
    · exact xi h j ne
    · exact skip h j
    · exact fun e => skip j h e.symm
    · exact pi (rp h) (rp j) ne
  have size := largest (X ∪ R) (union_subset xu (rp.trans pu)) valid
  rw [card_union_of_disjoint dj] at size
  have count : R.card + D.card = P.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  change X.card ≤ D.card
  omega

end
end Erdos151.BookThree
