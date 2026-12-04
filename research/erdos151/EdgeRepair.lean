import FormalConjectures.ErdosProblems.«151»

/-! A Ramsey-sized transfer for a book of missed maximal cliques in Erdős 151. -/

namespace Erdos151.EdgeRepair

open Finset SimpleGraph
open scoped Classical

variable {V : Type*}

/-- The two orientations are evaluated separately, on common neighbours only. -/
def gate (F : SimpleGraph V) (a b : V) (p : V → Bool) (x y : V) : Prop :=
  (x = a → F.Adj b y → p y = true) ∧ (x = b → F.Adj a y → p y = false)

def retained (F : SimpleGraph V) (a b : V) (p : V → Bool) : SimpleGraph V where
  Adj x y := F.Adj x y ∧ gate F a b p x y ∧ gate F a b p y x
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun x h => F.loopless.irrefl x h.1⟩

def repair (F : SimpleGraph V) (a b : V) (p : V → Bool) :=
  retained F a b p ⊔ edge a b

private theorem avoids_new_triangle (L : SimpleGraph V) (a b : V)
    (h : ∀ z, L.Adj a z → L.Adj b z → False)
    {x y z : V} (hxy : (edge a b).Adj x y)
    (hxz : (L ⊔ edge a b).Adj x z) (hyz : (L ⊔ edge a b).Adj y z) : False := by
  have h1 := hxz.ne
  have h2 := hyz.ne
  rw [edge_adj] at hxy
  simp only [sup_adj, edge_adj] at hxz hyz
  rcases hxy with ⟨(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩), _⟩ <;> grind

theorem repair_triangleFree (F : SimpleGraph V) (hF : F.CliqueFree 3)
    (a b : V) (p : V → Bool) : (repair F a b p).CliqueFree 3 := by
  let L := retained F a b p
  have dis : ∀ z, L.Adj a z → L.Adj b z → False := by
    intro z ha hb
    have t := ha.2.1.1 rfl hb.1
    have f := hb.2.1.2 rfl ha.1
    simp_all
  intro t ht
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := is3Clique_iff.mp ht
  change (L ⊔ edge a b).Adj x y at hxy
  change (L ⊔ edge a b).Adj x z at hxz
  change (L ⊔ edge a b).Adj y z at hyz
  rcases hxy with hxy | he
  · rcases hxz with hxz | he
    · rcases hyz with hyz | he
      · exact hF _ (is3Clique_triple_iff.mpr ⟨hxy.1,hxz.1,hyz.1⟩)
      · exact avoids_new_triangle L a b dis he (Or.inl hxy.symm) (Or.inl hxz.symm)
    · exact avoids_new_triangle L a b dis he (Or.inl hxy) hyz.symm
  · exact avoids_new_triangle L a b dis he hxz hyz

/-- Outside both endpoints, the two graphs have exactly the same edges. -/
private theorem keep_outside {F : SimpleGraph V} {a b x y : V} {p : V → Bool}
    (xa : x ≠ a) (xb : x ≠ b) (ya : y ≠ a) (yb : y ≠ b) (h : F.Adj x y) :
    (repair F a b p).Adj x y :=
  Or.inl ⟨h, by simp [gate,xa,xb], by simp [gate,ya,yb]⟩

/-- A dangerous row is an independent set one vertex below the target size which
forms a forbidden set when extended by its own endpoint. Private neighbours are excluded. -/
def Danger {n : ℕ} (G F : SimpleGraph (Fin n)) (a b : Fin n) (J : Finset (Fin n)) : Prop :=
  a ∉ J ∧ b ∉ J ∧ J.card + 1 = H n ∧ F.IsIndepSet (J : Set (Fin n)) ∧
    (∀ x ∈ J, F.Adj a x → F.Adj b x) ∧ ¬ G.IsCliqueTransversal (insert a J)ᶜ

private theorem attained {n : ℕ} (F : SimpleGraph (Fin n)) (hf : F.CliqueFree 3) :
    ∃ s, F.IsNIndepSet (H n) s := by
  have h0 : 0 ∈ {k | ∀ Q : SimpleGraph (Fin n), Q.CliqueFree 3 → ∃ t, Q.IsNIndepSet k t} :=
    fun _ _ => ⟨∅, by simp [isNIndepSet_iff]⟩
  exact (Nat.sSup_mem ⟨0,h0⟩ ⟨n, fun k hk => by
    obtain ⟨t, ht⟩ := hk F hf
    simpa [ht.card_eq] using t.card_le_univ⟩) F hf

private theorem outside_free {n : ℕ} {G F : SimpleGraph (Fin n)} {a b : Fin n}
    (book : ∀ K, G.IsBigMaximalClique K → F.IsIndepSet (K : Set (Fin n)) → a ∈ K ∧ b ∈ K)
    {S : Finset (Fin n)} (ind : F.IsIndepSet (S : Set (Fin n))) (ha : a ∉ S) :
    G.IsCliqueTransversal Sᶜ := by
  intro K hK
  by_contra! hn
  have sub : K ⊆ S := fun x hx => by simpa using hn x hx
  exact ha (sub (book K hK (ind.mono sub)).1)

/-- If adding the present endpoint does not produce a free set, the other
vertices form a dangerous row. The row cannot use a retained neighbour. -/
private theorem make_row {n : ℕ} {G F Q : SimpleGraph (Fin n)} {a b : Fin n}
    {I : Finset (Fin n)} (size : I.card = H n) (ind : Q.IsIndepSet (I : Set (Fin n)))
    (ha : a ∈ I) (hb : b ∉ I) (bad : ¬ G.IsCliqueTransversal Iᶜ)
    (away : ∀ x ∈ I.erase a, ∀ y ∈ I.erase a, F.Adj x y → Q.Adj x y)
    (priv : ∀ x ∈ I.erase a, F.Adj a x → ¬ F.Adj b x → Q.Adj a x) :
    Danger G F a b (I.erase a) := by
  refine ⟨notMem_erase _ _, fun h => hb (mem_of_mem_erase h), ?_, ?_, ?_, ?_⟩
  · rw [card_erase_of_mem ha]
    have := card_pos.mpr ⟨a,ha⟩
    omega
  · intro x hx y hy hne hxy
    exact ind (mem_of_mem_erase hx) (mem_of_mem_erase hy) hne (away x hx y hy hxy)
  · intro x hx hax
    by_contra hbx
    exact ind ha (mem_of_mem_erase hx) hax.ne (priv x hx hax hbx)
  · simpa [insert_erase ha] using bad

/-- A partition of the common neighbours certifies the original bound whenever
it hits every dangerous row on its required side. Every missed clique may
contain the same edge, so the theorem applies to an entire book of triangles. -/
theorem bound_of_split {n : ℕ} (G F : SimpleGraph (Fin n)) (hF : F.CliqueFree 3)
    (a b : Fin n) (hab : a ≠ b)
    (book : ∀ K, G.IsBigMaximalClique K → F.IsIndepSet (K : Set (Fin n)) → a ∈ K ∧ b ∈ K)
    (p : Fin n → Bool)
    (left : ∀ J, Danger G F a b J → ∃ x ∈ J, F.Adj a x ∧ F.Adj b x ∧ p x = true)
    (right : ∀ J, Danger G F b a J → ∃ x ∈ J, F.Adj a x ∧ F.Adj b x ∧ p x = false) :
    G.cliqueTransversalNumber ≤ n - H n := by
  let Q := repair F a b p
  obtain ⟨I,hI⟩ := attained Q (repair_triangleFree F hF a b p)
  have ind := hI.isIndepSet
  have habQ : Q.Adj a b := Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,hab⟩)
  have free : G.IsCliqueTransversal Iᶜ := by
    by_contra bad
    by_cases ha : a ∈ I
    · have hb : b ∉ I := fun h => ind ha h hab habQ
      have row : Danger G F a b (I.erase a) := by
        apply make_row hI.card_eq ind ha hb bad
        · intro x hx y hy hxy
          exact keep_outside (mem_erase.mp hx).1 (fun e => hb (e ▸ mem_of_mem_erase hx))
            (mem_erase.mp hy).1 (fun e => hb (e ▸ mem_of_mem_erase hy)) hxy
        · intro x hx hax hbx
          have xa := (mem_erase.mp hx).1
          have xb : x ≠ b := fun e => hb (e ▸ mem_of_mem_erase hx)
          exact Or.inl ⟨hax, by simp [gate,hab,hbx], by simp [gate,xa,xb]⟩
      obtain ⟨x,hx,hax,_,hp⟩ := left _ row
      have xa := (mem_erase.mp hx).1
      have xb : x ≠ b := fun e => hb (e ▸ mem_of_mem_erase hx)
      exact ind ha (mem_of_mem_erase hx) hax.ne (Or.inl
        ⟨hax, by simp [gate,hp,hab], by simp [gate,xa,xb]⟩)
    · by_cases hb : b ∈ I
      · have row : Danger G F b a (I.erase b) := by
          apply make_row hI.card_eq ind hb ha bad
          · intro x hx y hy hxy
            exact keep_outside (fun e => ha (e ▸ mem_of_mem_erase hx)) (mem_erase.mp hx).1
              (fun e => ha (e ▸ mem_of_mem_erase hy)) (mem_erase.mp hy).1 hxy
          · intro x hx hbx hax
            have xb := (mem_erase.mp hx).1
            have xa : x ≠ a := fun e => ha (e ▸ mem_of_mem_erase hx)
            exact Or.inl ⟨hbx, by simp [gate,hab.symm,hax], by simp [gate,xa,xb]⟩
        obtain ⟨x,hx,_,hbx,hp⟩ := right _ row
        have xb := (mem_erase.mp hx).1
        have xa : x ≠ a := fun e => ha (e ▸ mem_of_mem_erase hx)
        exact ind hb (mem_of_mem_erase hx) hbx.ne (Or.inl
          ⟨hbx, by simp [gate,hp,hab.symm], by simp [gate,xa,xb]⟩)
      · apply bad (outside_free book (S := I) ?_ ha)
        intro x hx y hy hne hxy
        exact ind hx hy hne (keep_outside (fun e => ha (e ▸ hx)) (fun e => hb (e ▸ hx))
          (fun e => ha (e ▸ hy)) (fun e => hb (e ▸ hy)) hxy)
  exact Nat.sInf_le ⟨Iᶜ, free, by rw [card_compl, Fintype.card_fin, hI.card_eq]⟩


/-- The common neighbours of an edge in a K4-free graph are independent. -/
private theorem common_independent {n : ℕ} {G : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4) {u v : Fin n} (huv : G.Adj u v) {x y : Fin n}
    (ux : G.Adj u x) (vx : G.Adj v x) (uy : G.Adj u y) (vy : G.Adj v y) :
    ¬ G.Adj x y := by
  intro xy
  have tri : G.IsNClique 3 {v,x,y} := is3Clique_triple_iff.mpr ⟨vx,vy,xy⟩
  apply h4 _ (tri.insert (a := u) ?_)
  intro z hz
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl | rfl <;> assumption

/-- A certificate involving only the graph on the vertices other than v.
A represents the neighbours of v in the comparison. T represents the other
tips of the missed triangles on the edge vi. Their possible incidences are
bounded by triangle-freeness of F and four-clique-freeness of G. -/
def BaseTest {n : ℕ} (F : SimpleGraph (Fin n)) (v i : Fin n) (s : ℕ) : Prop :=
  ∀ A T : Finset (Fin n), v ∉ A → i ∉ A → v ∉ T → i ∉ T → Disjoint A T →
    F.IsIndepSet (A : Set (Fin n)) → F.IsIndepSet (T : Set (Fin n)) →
    (∀ t ∈ T, ¬ F.Adj i t) →
    (∀ x ∈ A, F.Adj i x → ∀ t ∈ T, ¬ F.Adj x t) →
    ∃ S : Finset (Fin n), v ∉ S ∧ S.card = s ∧ F.IsIndepSet (S : Set (Fin n)) ∧
      Disjoint S A ∧ (i ∉ S ∨ Disjoint S T)

/-- Transfers a finite base-graph certificate to the declared Erdős 151 bound. -/
theorem bound_of_baseTest {n s : ℕ} (G F : SimpleGraph (Fin n)) (hFG : F ≤ G)
    (h4 : G.CliqueFree 4) (h3 : F.CliqueFree 3) (v i : Fin n) (hvi : G.Adj v i)
    (missing : ¬ F.Adj v i) (size : H n ≤ s+1)
    (book : ∀ K, G.IsBigMaximalClique K → F.IsIndepSet (K : Set (Fin n)) →
      v ∈ K ∧ i ∈ K ∧ ∃ t ∈ K, t ≠ v ∧ t ≠ i)
    (test : BaseTest F v i s) : G.cliqueTransversalNumber ≤ n - H n := by
  let A := univ.filter (F.Adj v)
  let T := univ.filter (fun t => G.Adj v t ∧ G.Adj i t ∧ ¬ F.Adj v t ∧ ¬ F.Adj i t)
  have atest (x : Fin n) : x ∈ A ↔ F.Adj v x := by simp [A]
  have ttest (x : Fin n) : x ∈ T ↔ G.Adj v x ∧ G.Adj i x ∧ ¬ F.Adj v x ∧ ¬ F.Adj i x := by simp [T]
  have ai : F.IsIndepSet (A : Set (Fin n)) := by
    intro x hx y hy hxy hadj
    exact h3 _ (is3Clique_triple_iff.mpr ⟨(atest x).mp hx,(atest y).mp hy,hadj⟩)
  have ti : F.IsIndepSet (T : Set (Fin n)) := by
    intro x hx y hy _ hxy
    obtain ⟨vx,ix,_⟩ := (ttest x).mp hx
    obtain ⟨vy,iy,_⟩ := (ttest y).mp hy
    exact common_independent h4 hvi vx ix vy iy (hFG hxy)
  have atdis : Disjoint A T := disjoint_left.mpr fun x hx ht => ((ttest x).mp ht).2.2.1 ((atest x).mp hx)
  obtain ⟨S,hv,hcard,ind,sa,avoid⟩ := test A T
    (by simp [A]) (by simpa [A] using missing) (by simp [T]) (by simp [T]) atdis ai ti
    (fun t ht => ((ttest t).mp ht).2.2.2) (by
      intro x hx ix t ht hxt
      obtain ⟨vt,it,_⟩ := (ttest t).mp ht
      exact common_independent h4 hvi (hFG ((atest x).mp hx)) (hFG ix) vt it (hFG hxt))
  let I := insert v S
  have fi : F.IsIndepSet (I : Set (Fin n)) := by
    intro x hx y hy hne e
    by_cases ex : x = v
    · subst x
      have ys : y ∈ S := (mem_insert.mp hy).resolve_left hne.symm
      exact disjoint_left.mp sa ys ((atest y).mpr e)
    · have xs : x ∈ S := (mem_insert.mp hx).resolve_left ex
      by_cases ey : y = v
      · subst y
        exact disjoint_left.mp sa xs ((atest x).mpr e.symm)
      · exact ind xs ((mem_insert.mp hy).resolve_left ey) hne e
  have free : G.IsCliqueTransversal Iᶜ := by
    intro K hk
    by_contra! contra
    have sub : K ⊆ I := fun x hx => by simpa using contra x hx
    have ik := fi.mono sub
    obtain ⟨vk,ik',t,tk,tv,ti'⟩ := book K hk ik
    have ts : t ∈ S := (mem_insert.mp (sub tk)).resolve_left tv
    have is : i ∈ S := (mem_insert.mp (sub ik')).resolve_left hvi.ne.symm
    have tt : t ∈ T := (ttest t).mpr ⟨hk.1.1 vk tk tv.symm, hk.1.1 ik' tk ti'.symm,
      ik vk tk tv.symm, ik ik' tk ti'.symm⟩
    exact avoid.elim (fun hi => hi is) (fun dt => disjoint_left.mp dt ts tt)
  have cc : I.card = s+1 := by simp [I,hv,hcard]
  have upper : G.cliqueTransversalNumber ≤ n - (s+1) :=
    Nat.sInf_le ⟨Iᶜ,free,by rw [card_compl,Fintype.card_fin,cc]⟩
  omega

end Erdos151.EdgeRepair
