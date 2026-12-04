import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic

/-! The strict directed-pair exchange for maximum induced triangle-free sets. -/

namespace Erdos151.SafePairExchange

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [DecidableEq V]

/-- An outside page sees both roots. Deleting them covers all its old
blockers, and every surviving contact is a neighbor of a root. -/
structure Admissible (G : SimpleGraph V) (S : Finset V) (s t p : V) : Prop where
  outside : p ∉ S
  first : G.Adj s p
  second : G.Adj t p
  cover : ∀ a ∈ S \ {s,t}, ∀ b ∈ S \ {s,t}, G.Adj p a → G.Adj p b → ¬ G.Adj a b
  dominate : ∀ a ∈ S \ {s,t}, G.Adj p a → G.Adj s a ∨ G.Adj t a

/-- A page is safe for a substitute at the first root when each
surviving contact shared with that substitute neighbors the root. -/
def SafeAt (G : SimpleGraph V) (S : Finset V) (s t y p : V) : Prop :=
  ∀ a ∈ S \ {s,t}, G.Adj y a → G.Adj p a → G.Adj s a

private theorem free_three_iff (G : SimpleGraph V) (U : Finset V) :
    G.CliqueFreeOn (U : Set V) 3 ↔
      ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, G.Adj a b → G.Adj a c → ¬ G.Adj b c := by
  classical
  constructor
  · intro free a ha b hb c hc ab ac bc
    apply free (t := {a,b,c}) ?_ (is3Clique_triple_iff.mpr ⟨ab,ac,bc⟩)
    simp only [coe_insert, coe_singleton, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨ha,hb,hc⟩
  · intro no t inside tri
    obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := is3Clique_iff.mp tri
    exact no a (inside (by simp)) b (inside (by simp)) c (inside (by simp)) ab ac bc

private theorem no_link_triangle {G : SimpleGraph V} (four : G.CliqueFree 4)
    {r a b c : V} (ra : G.Adj r a) (rb : G.Adj r b) (rc : G.Adj r c)
    (ab : G.Adj a b) (ac : G.Adj a c) : ¬ G.Adj b c := by
  classical
  have all : G.CliqueFreeOn Set.univ (3 + 1) := fun _ _ => four _
  have link : G.CliqueFreeOn (G.neighborSet r) 3 := by
    simpa using (CliqueFreeOn.of_succ G all (Set.mem_univ r))
  intro bc
  apply link (t := {a,b,c}) ?_ (is3Clique_triple_iff.mpr ⟨ab,ac,bc⟩)
  simp only [coe_insert, coe_singleton, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨ra,rb,rc⟩

private theorem free_union {G : SimpleGraph V} {O P : Finset V}
    (old : G.CliqueFreeOn (O : Set V) 3) (pages : G.CliqueFreeOn (P : Set V) 3)
    (twoOld : ∀ p ∈ P, ∀ a ∈ O, ∀ b ∈ O, G.Adj p a → G.Adj p b → ¬ G.Adj a b)
    (twoNew : ∀ x ∈ O, ∀ p ∈ P, ∀ q ∈ P, G.Adj x p → G.Adj x q → ¬ G.Adj p q) :
    G.CliqueFreeOn ((O ∪ P : Finset V) : Set V) 3 := by
  apply (free_three_iff G _).mpr
  intro a ha b hb c hc ab ac bc
  rcases mem_union.mp ha with ao | ap <;>
    rcases mem_union.mp hb with bo | bp <;>
    rcases mem_union.mp hc with co | cp
  · exact (free_three_iff G _).mp old _ ao _ bo _ co ab ac bc
  · exact twoOld _ cp _ ao _ bo ac.symm bc.symm ab
  · exact twoOld _ bp _ ao _ co ab.symm bc ac
  · exact twoNew _ ao _ bp _ cp ab ac bc
  · exact twoOld _ ap _ bo _ co ab ac bc
  · exact twoNew _ bo _ ap _ cp ab.symm bc ac
  · exact twoNew _ co _ ap _ bp ac.symm bc.symm ab
  · exact (free_three_iff G _).mp pages _ ap _ bp _ cp ab ac bc

/-- At a maximum induced triangle-free set, at most one admissible page
distinct from a given substitute can use a directed pair safely. -/
theorem no_doubling {G : SimpleGraph V} (four : G.CliqueFree 4)
    (S : Finset V) {s t y u v : V} (hs : s ∈ S) (ht : t ∈ S) (hst : s ≠ t)
    (old : G.CliqueFreeOn (S : Set V) 3)
    (maximum : ∀ T : Finset V, G.CliqueFreeOn (T : Set V) 3 → T.card ≤ S.card)
    (yo : y ∉ S) (sy : G.Adj s y)
    (substitute : G.CliqueFreeOn ((insert y (S.erase s) : Finset V) : Set V) 3)
    (au : Admissible G S s t u) (av : Admissible G S s t v)
    (yu : y ≠ u) (yv : y ≠ v)
    (su : SafeAt G S s t y u) (sv : SafeAt G S s t y v) :
    u = v := by
  classical
  by_contra uv
  let O := S \ {s,t}
  let P : Finset V := {y,u,v}
  have casesP {p : V} (hp : p ∈ P) : p=y ∨ p=u ∨ p=v := by
    simpa [P] using hp
  have as_page {p : V} (hp : p ∈ P) (hpy : p ≠ y) : Admissible G S s t p := by
    rcases casesP hp with rfl | rfl | rfl
    · exact (hpy rfl).elim
    · exact au
    · exact av
  have near {p : V} (hp : p ∈ P) : G.Adj s p := by
    rcases casesP hp with rfl | rfl | rfl
    · exact sy
    · exact au.first
    · exact av.first
  have os : O ⊆ S := sdiff_subset
  have erase_sub {x : V} (hx : x ∈ O) : x ∈ insert y (S.erase s) := by
    apply mem_insert_of_mem
    refine mem_erase.mpr ⟨?_,os hx⟩
    intro heq
    exact (mem_sdiff.mp hx).2 (by simp [heq])
  have common {x p : V} (hx : x ∈ O) (hp : p ∈ P) (hpy : p ≠ y)
      (xy : G.Adj x y) (xp : G.Adj x p) : G.Adj s x := by
    rcases casesP hp with rfl | rfl | rfl
    · exact (hpy rfl).elim
    · exact su x hx xy.symm xp.symm
    · exact sv x hx xy.symm xp.symm
  have union_free : G.CliqueFreeOn ((O ∪ P : Finset V) : Set V) 3 := by
    apply free_union (CliqueFreeOn.subset G (show (O : Set V) ⊆ S from os) old)
    · apply (free_three_iff G _).mpr
      intro a ha b hb c hc
      exact no_link_triangle four (near ha) (near hb) (near hc)
    · intro p hp a ha b hb pa pb
      by_cases py : p = y
      · subst p
        exact (free_three_iff G _).mp substitute _ (mem_insert_self _ _) _
          (erase_sub ha) _ (erase_sub hb) pa pb
      · exact (as_page hp py).cover a ha b hb pa pb
    · intro x hx p hp q hq xp xq pq
      by_cases sx : G.Adj s x
      · exact no_link_triangle four sx (near hp) (near hq) xp xq pq
      have py : p ≠ y := by
        rintro rfl
        exact sx (common hx hq pq.ne.symm xp xq)
      have qy : q ≠ y := by
        rintro rfl
        exact sx (common hx hp pq.ne xq xp)
      have tx := ((as_page hp py).dominate x hx xp.symm).resolve_left sx
      exact no_link_triangle four tx (as_page hp py).second (as_page hq qy).second xp xq pq
  have dis : Disjoint O P := by
    apply Finset.disjoint_left.mpr
    intro p ho hp
    rcases casesP hp with rfl | rfl | rfl
    · exact yo (os ho)
    · exact au.outside (os ho)
    · exact av.outside (os ho)
  have larger := maximum _ union_free
  rw [card_union_of_disjoint dis] at larger
  have hp : P.card = 3 := card_triple_eq_three_iff.mpr ⟨yu,yv,uv⟩
  have inside : ({s,t} : Finset V) ⊆ S := by
    intro a ha
    rcases mem_insert.mp ha with rfl | hat
    · exact hs
    · simpa [mem_singleton.mp hat] using ht
  have deleted : O.card + ({s,t} : Finset V).card = S.card := card_sdiff_add_card_eq_card inside
  rw [card_pair hst] at deleted
  omega

#print axioms no_doubling

/-- A set avoids the marked edges of the host. -/
def AvoidsMarked (F : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ¬ F.Adj a b

/-- Remove the shared remotes and the root. Any family of pages satisfying
the surviving-contact conditions, including pages on protected edges, then
fits in an admissible set. The conclusion accounts for every removed vertex. -/
theorem remote_packing {G F : SimpleGraph V} (four : G.CliqueFree 4)
    (bare : ∀ {a b z : V}, F.Adj a b → G.Adj z a → ¬ G.Adj z b)
    (S T P : Finset V) (s : V) (m : ℕ)
    (old : G.CliqueFreeOn (S : Set V) 3) (unmarked : AvoidsMarked F S)
    (inside : T ⊆ S) (outside : Disjoint S P)
    (near : ∀ p ∈ P, G.Adj s p)
    (blockers : ∀ p ∈ P, ∀ a ∈ S \ T, ∀ b ∈ S \ T,
      G.Adj p a → G.Adj p b → ¬ G.Adj a b)
    (remotes : ∀ x ∈ S \ T, ¬ G.Adj s x → ∀ p ∈ P, ∀ q ∈ P,
      G.Adj x p → G.Adj x q → ¬ G.Adj p q)
    (clean : ∀ x ∈ S \ T, ¬ G.Adj s x → ∀ p ∈ P, ¬ F.Adj x p)
    (bound : ∀ A : Finset V, G.CliqueFreeOn (A : Set V) 3 →
      AvoidsMarked F A → A.card ≤ m) :
    S.card + P.card ≤ m + T.card := by
  classical
  let O := S \ T
  have sub : O ⊆ S := sdiff_subset
  have tri : G.CliqueFreeOn ((O ∪ P : Finset V) : Set V) 3 := by
    apply free_union (CliqueFreeOn.subset G (show (O : Set V) ⊆ S from sub) old)
    · apply (free_three_iff G _).mpr
      intro a ha b hb c hc
      exact no_link_triangle four (near a ha) (near b hb) (near c hc)
    · exact blockers
    · intro x hx p hp q hq xp xq
      by_cases sx : G.Adj s x
      · exact no_link_triangle four sx (near p hp) (near q hq) xp xq
      · exact remotes x hx sx p hp q hq xp xq
  have cross (x : V) (hx : x ∈ O) (p : V) (hp : p ∈ P) : ¬ F.Adj x p := by
    by_cases sx : G.Adj s x
    · exact fun f => bare f sx (near p hp)
    · exact clean x hx sx p hp
  have noMark : AvoidsMarked F (O ∪ P) := by
    intro x hx y hy
    rcases mem_union.mp hx with xo | xp <;> rcases mem_union.mp hy with yo | yp
    · exact unmarked x (sub xo) y (sub yo)
    · exact cross x xo y yp
    · exact fun f => cross y yo x xp f.symm
    · exact fun f => bare f (near x xp) (near y yp)
  have dis : Disjoint O P := Finset.disjoint_left.mpr
    fun _ ho hp => (Finset.disjoint_left.mp outside) (sub ho) hp
  have limit := bound _ tri noMark
  rw [card_union_of_disjoint dis] at limit
  have removed : O.card + T.card = S.card := card_sdiff_add_card_eq_card inside
  omega

#print axioms remote_packing

/-- Simultaneous use of an opposite pair after deleting one shared remote.
At a maximum set, two ordinary substitutes with the same remote therefore
leave room for at most one other admissible page; if the partner is the
remote itself, no other page fits. -/
theorem shared_remote_pair_capacity {G : SimpleGraph V} (four : G.CliqueFree 4)
    (S Y P : Finset V) (s t z : V) (hs : s ∈ S) (ht : t ∈ S) (hz : z ∈ S)
    (old : G.CliqueFreeOn (S : Set V) 3)
    (maximum : ∀ A : Finset V, G.CliqueFreeOn (A : Set V) 3 → A.card ≤ S.card)
    (anchors : ∀ y ∈ Y, y ∉ S ∧ G.Adj s y ∧
      ∀ a ∈ S \ {s,z}, G.Adj y a → G.Adj s a)
    (pages : ∀ p ∈ P, Admissible G S s t p) (separate : Disjoint Y P) :
    Y.card + P.card ≤ ({s,t,z} : Finset V).card := by
  classical
  let D : Finset V := {s,t,z}
  let O := S \ D
  let A := Y ∪ P
  have os : O ⊆ S := sdiff_subset
  have noPair {a : V} (ha : a ∈ O) : a ∈ S \ {s,t} := by
    rcases mem_sdiff.mp ha with ⟨ha, outside⟩
    exact mem_sdiff.mpr ⟨ha, fun h => outside (by simp_all [D])⟩
  have noRemote {a : V} (ha : a ∈ O) : a ∈ S \ {s,z} := by
    rcases mem_sdiff.mp ha with ⟨ha, outside⟩
    exact mem_sdiff.mpr ⟨ha, fun h => outside (by simp_all [D])⟩
  have near {p : V} (hp : p ∈ A) : G.Adj s p := by
    rcases mem_union.mp hp with hy | hq
    · exact (anchors p hy).2.1
    · exact (pages p hq).first
  have tri : G.CliqueFreeOn ((O ∪ A : Finset V) : Set V) 3 := by
    apply free_union (CliqueFreeOn.subset G (show (O : Set V) ⊆ S from os) old)
    · apply (free_three_iff G _).mpr
      intro p hp q hq u hu
      exact no_link_triangle four (near hp) (near hq) (near hu)
    · intro p hp x hx y hy px py
      rcases mem_union.mp hp with hY | hP
      · have h := anchors p hY
        exact no_link_triangle four h.2.1 (h.2.2 x (noRemote hx) px)
          (h.2.2 y (noRemote hy) py) px py
      · exact (pages p hP).cover x (noPair hx) y (noPair hy) px py
    · intro x hx p hp q hq xp xq
      by_cases sx : G.Adj s x
      · exact no_link_triangle four sx (near hp) (near hq) xp xq
      · have inP (u : V) (hu : u ∈ A) (xu : G.Adj x u) : u ∈ P := by
          rcases mem_union.mp hu with hy | h
          · exact False.elim (sx ((anchors u hy).2.2 x (noRemote hx) xu.symm))
          · exact h
        have ap := pages p (inP p hp xp)
        have aq := pages q (inP q hq xq)
        have tx := (ap.dominate x (noPair hx) xp.symm).resolve_left sx
        exact no_link_triangle four tx ap.second aq.second xp xq
  have dis : Disjoint O A := by
    apply Finset.disjoint_left.mpr
    intro u hu hA
    rcases mem_union.mp hA with hY | hP
    · exact (anchors u hY).1 (os hu)
    · exact (pages u hP).outside (os hu)
  have cover : D ⊆ S := by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact hs
    rcases mem_insert.mp ha with rfl | ha
    · exact ht
    · simpa [mem_singleton.mp ha] using hz
  have size := maximum _ tri
  rw [card_union_of_disjoint dis] at size
  have asize : A.card = Y.card + P.card := card_union_of_disjoint separate
  have dsize : O.card + D.card = S.card := card_sdiff_add_card_eq_card cover
  change Y.card + P.card ≤ D.card
  omega

#print axioms shared_remote_pair_capacity

end Erdos151.SafePairExchange
