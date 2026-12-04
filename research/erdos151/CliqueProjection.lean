import FormalConjectures.ErdosProblems.«151»

/-! Transfer of free sets through maps preserving maximal nontrivial cliques. -/
namespace Erdos151.CliqueProjection
open Finset SimpleGraph
open scoped Classical

variable {n m q : ℕ} {G : SimpleGraph (Fin n)} {Q : SimpleGraph (Fin m)}

def CoversCliques (p : Fin n → Fin m) (G : SimpleGraph (Fin n)) (Q : SimpleGraph (Fin m)) : Prop :=
  ∀ K, G.IsBigMaximalClique K → ∃ L, Q.IsBigMaximalClique L ∧ L ⊆ K.image p

/-- It suffices that the image of every nontrivial maximal host clique contains
a nontrivial maximal clique of the template. -/
theorem lift_free (p : Fin n → Fin m) (h : CoversCliques p G Q)
    (S : Finset (Fin m)) (hs : Q.IsCliqueTransversal Sᶜ) :
    G.IsCliqueTransversal (univ.filter (fun x => p x ∈ S))ᶜ := by
  intro K hk
  obtain ⟨L,hl,inc⟩ := h K hk
  obtain ⟨y,hy,hys⟩ := hs L hl
  obtain ⟨x,hx,ex⟩ := mem_image.mp (inc hy)
  exact ⟨x,hx,by simpa [ex] using hys⟩

/-- A color class in the template lifts with its full weight in the host. -/
theorem color_bound (p : Fin n → Fin m) (h : CoversCliques p G Q)
    (c : Fin m → Fin q)
    (hc : ∀ i, Q.IsCliqueTransversal (univ.filter (fun x => c x = i))ᶜ)
    (k : ℕ) (size : q * k < n) : G.cliqueTransversalNumber ≤ n - (k+1) := by
  obtain ⟨i, hi⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (fun x => c (p x))
      (n := k) (by simpa using size)
  have hit := lift_free p h _ (hc i)
  simp only [mem_filter, mem_univ, true_and] at hit
  have bound : G.cliqueTransversalNumber ≤ (univ.filter (fun x => c (p x) = i))ᶜ.card :=
    Nat.sInf_le ⟨_, hit, rfl⟩
  rw [card_compl,Fintype.card_fin] at bound
  exact bound.trans (Nat.sub_le_sub_left hi n)

/-- A neighborhood of the template lifts even when no vertex of the host
sees all of its preimage. -/
theorem neighborhood_bound (p : Fin n → Fin m) (h : CoversCliques p G Q)
    (v : Fin m) :
    G.cliqueTransversalNumber ≤ n - (univ.filter (fun x => Q.Adj v (p x))).card := by
  have ht : Q.IsCliqueTransversal (Q.neighborFinset v)ᶜ := by
    intro K hk
    by_contra! hn
    have adj (x) (hx : x ∈ K) : Q.Adj v x := by simpa using hn x hx
    have ins : Q.IsClique (↑(insert v K) : Set (Fin m)) := by
      rw [coe_insert]
      exact hk.1.1.insert (fun x hx _ => adj x hx)
    exact Q.irrefl (adj _ (hk.1.2 ins (subset_insert _ _) (mem_insert_self _ _)))
  have hg := lift_free p h _ ht
  simp only [mem_neighborFinset] at hg
  apply Nat.sInf_le
  exact ⟨_,hg,by rw [card_compl,Fintype.card_fin]⟩

/-- For complete independent-part blow-ups the projection sends maximal
cliques onto maximal cliques. -/
theorem of_blowup (p : Fin n → Fin m) (surj : Function.Surjective p)
    (adj : ∀ x y, G.Adj x y ↔ Q.Adj (p x) (p y)) : CoversCliques p G Q := by
  intro K hk
  have inj : Set.InjOn p (K : Set (Fin n)) := by
    intro x hx y hy eq
    by_contra ne
    exact ((adj x y).1 (hk.1.1 hx hy ne)).ne eq
  have cl : Q.IsClique (↑(K.image p) : Set (Fin m)) := by
    intro a ha b hb ne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact (adj x y).1 (hk.1.1 hx hy (fun eq => ne (congrArg p eq)))
  refine ⟨K.image p, ⟨⟨cl,?_⟩,?_⟩,Subset.rfl⟩
  · intro T ht sub a ha
    by_contra hn
    obtain ⟨x,rfl⟩ := surj a
    have ck : G.IsClique (↑(insert x K) : Set (Fin n)) := by
      rw [coe_insert]
      apply hk.1.1.insert
      intro y hy _
      have iy := mem_image_of_mem p hy
      exact (adj x y).2 (ht ha (sub iy) (fun eq => hn (eq ▸ iy)))
    exact hn (mem_image_of_mem p (hk.1.2 ck (subset_insert _ _) (mem_insert_self _ _)))
  · simpa [card_image_of_injOn inj] using hk.2

/-- In a K₄-free template the condition on a graph homomorphism reduces to
preserving edges that lie in no triangle. -/
theorem of_bare_edges (p : Fin n → Fin m) (hom : ∀ {x y}, G.Adj x y → Q.Adj (p x) (p y))
    (h4 : Q.CliqueFree 4)
    (bare : ∀ {x y}, G.Adj x y → (¬ ∃ z, G.Adj x z ∧ G.Adj y z) →
      ¬ ∃ z, Q.Adj (p x) z ∧ Q.Adj (p y) z) : CoversCliques p G Q := by
  intro K hk
  have inj : Set.InjOn p (K : Set (Fin n)) := by
    intro x hx y hy eq
    by_contra ne
    exact (hom (hk.1.1 hx hy ne)).ne eq
  have eqcard := card_image_of_injOn inj
  have cl : Q.IsClique (↑(K.image p) : Set (Fin m)) := by
    intro a ha b hb ne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact hom (hk.1.1 hx hy (fun eq => ne (congrArg p eq)))
  refine ⟨K.image p, ⟨⟨cl,?_⟩,eqcard ▸ hk.2⟩,Subset.rfl⟩
  intro T hc inc
  by_cases three : 3 ≤ K.card
  · have lt : T.card < 4 := by
      by_contra! large
      exact h4.mono large T ⟨hc,rfl⟩
    have equal := eq_of_subset_of_card_le inc (by omega)
    exact equal ▸ Subset.rfl
  · have two : K.card = 2 := by have hh := hk.2; omega
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp two
    have xy : G.Adj x y := hk.1.1 (by simp) (by simp) ne
    have naked : ¬ ∃ z, G.Adj x z ∧ G.Adj y z := by
      rintro ⟨z,xz,yz⟩
      have ins : G.IsClique (↑(insert z ({x,y} : Finset (Fin n))) : Set (Fin n)) := by
        rw [coe_insert]
        apply hk.1.1.insert
        intro w hw _
        rcases mem_insert.mp hw with rfl | h
        · exact xz.symm
        · exact (mem_singleton.mp h) ▸ yz.symm
      have hz := hk.1.2 ins (subset_insert _ _) (mem_insert_self _ _)
      simp only [mem_insert,mem_singleton] at hz
      exact hz.elim xz.ne.symm yz.ne.symm
    intro z hz
    by_contra no
    have hx : p x ∈ ({x,y} : Finset _).image p := mem_image_of_mem p (by simp)
    have hy : p y ∈ ({x,y} : Finset _).image p := mem_image_of_mem p (by simp)
    exact bare xy naked ⟨z,hc (inc hx) hz (fun e => no (e ▸ hx)),
      hc (inc hy) hz (fun e => no (e ▸ hy))⟩

end Erdos151.CliqueProjection
