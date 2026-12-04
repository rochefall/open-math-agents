import FormalConjectures.ErdosProblems.«151»

/-! Fixed-size sampling with one deletion per active family of obstructions.
A family has a nonempty shared spine and a set of possible page vertices. -/
namespace Erdos151.GlobalSampling
open Finset SimpleGraph
open scoped Classical BigOperators

variable {n : ℕ} {ι : Type*}
local notation "V" => Fin n

/-- A group costs one deletion exactly when the sample contains its spine
and at least one of its pages. -/
def active (E P S : Finset V) : Prop := E ⊆ S ∧ ¬ Disjoint S P

/-- Exact count over all size-s samples, including spines larger than s. -/
def cost (w s r t : ℕ) : ℕ :=
  if r ≤ s then (w-r).choose (s-r) - (w-t-r).choose (s-r) else 0

theorem active_count {W E P : Finset V} (s : ℕ)
    (ew : E ⊆ W) (pw : P ⊆ W) (sep : Disjoint E P) :
    ((W.powersetCard s).filter (active E P)).card = cost W.card s E.card P.card := by
  classical
  by_cases h : E.card ≤ s
  · let all' := (W.powersetCard s).filter (E ⊆ ·)
    let silent := ((W \ P).powersetCard s).filter (E ⊆ ·)
    have sub : silent ⊆ all' := by
      intro S hs
      obtain ⟨mem,es⟩ := mem_filter.mp hs
      obtain ⟨sw,sz⟩ := mem_powersetCard.mp mem
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sw.trans sdiff_subset,sz⟩,es⟩
    have eq : (W.powersetCard s).filter (active E P) = all' \ silent := by
      ext S
      simp only [all',silent,active,mem_filter,mem_sdiff,mem_powersetCard]
      have equiv : S ⊆ W \ P ↔ S ⊆ W ∧ Disjoint S P := by
        constructor
        · intro z
          exact ⟨z.trans sdiff_subset,disjoint_left.mpr (fun x hx hp => (mem_sdiff.mp (z hx)).2 hp)⟩
        · rintro ⟨z,d⟩ x hx
          exact mem_sdiff.mpr ⟨z hx,fun hp => disjoint_left.mp d hx hp⟩
      rw [equiv]
      tauto
    have ep : E ⊆ W \ P := fun x hx => mem_sdiff.mpr ⟨ew hx,fun hp => disjoint_left.mp sep hx hp⟩
    rw [eq,card_sdiff_of_subset sub]
    simp only [all',silent,card_filter_powersetCard_subset E W s ew h,
      card_filter_powersetCard_subset E (W \ P) s ep h,card_sdiff_of_subset pw,cost,if_pos h]
  · have empty : (W.powersetCard s).filter (active E P) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro S hs
      obtain ⟨ht,es,_⟩ := mem_filter.mp hs
      exact h ((card_le_card es).trans_eq (mem_powersetCard.mp ht).2)
    rw [empty]
    simp [cost,h]

/-- If each relevant maximal clique contains a spine and one of its pages,
deleting one representative of each active spine makes the sample free. -/
theorem trial (G : SimpleGraph V) (W S : Finset V) (I : Finset ι)
    (E P : ι → Finset V) (root : ι → V) (sw : S ⊆ W)
    (roots : ∀ i ∈ I, root i ∈ E i)
    (cover : ∀ K, G.IsBigMaximalClique K → K ⊆ W →
      ∃ i ∈ I, E i ⊆ K ∧ ¬ Disjoint K (P i)) :
    S.card ≤ n-G.cliqueTransversalNumber + (I.filter (fun i => active (E i) (P i) S)).card := by
  classical
  let live := I.filter (fun i => active (E i) (P i) S)
  let D := live.image root
  let A := S \ D
  have as' : A ⊆ S := sdiff_subset
  have hit : G.IsCliqueTransversal Aᶜ := by
    intro K hk
    by_contra! no
    have ka : K ⊆ A := fun x hx => by simpa using no x hx
    obtain ⟨i,hi,ek,meet⟩ := cover K hk (ka.trans (as'.trans sw))
    have inside := ek.trans (ka.trans as')
    have act : i ∈ live := mem_filter.mpr ⟨hi,inside,fun z => meet (z.mono_left (ka.trans as'))⟩
    have old := ka (ek (roots i hi))
    exact (mem_sdiff.mp old).2 (mem_image_of_mem root act)
  have upper := Nat.sInf_le (show Aᶜ.card ∈ {k | ∃ U, G.IsCliqueTransversal U ∧ U.card = k}
    from ⟨Aᶜ,hit,rfl⟩)
  change G.cliqueTransversalNumber ≤ Aᶜ.card at upper
  rw [card_compl,Fintype.card_fin] at upper
  have within := card_le_univ A
  rw [Fintype.card_fin] at within
  have rem : S.card ≤ A.card + D.card := card_le_card_sdiff_add_card
  have loss : D.card ≤ live.card := card_image_le
  change S.card ≤ n-G.cliqueTransversalNumber + live.card
  omega

/-- An integer-only bound for any host and any collection of books and
bare-edge stars covering its maximal cliques inside W. -/
theorem book_bound (G : SimpleGraph V) (W : Finset V) (I : Finset ι)
    (E P : ι → Finset V) (root : ι → V) (s : ℕ)
    (roots : ∀ i ∈ I, root i ∈ E i)
    (shape : ∀ i ∈ I, E i ⊆ W ∧ P i ⊆ W ∧ Disjoint (E i) (P i))
    (cover : ∀ K, G.IsBigMaximalClique K → K ⊆ W →
      ∃ i ∈ I, E i ⊆ K ∧ ¬ Disjoint K (P i)) :
    W.card.choose s * s ≤ W.card.choose s * (n-G.cliqueTransversalNumber) +
      ∑ i ∈ I, cost W.card s (E i).card (P i).card := by
  classical
  let trials := W.powersetCard s
  have one (S : Finset V) (hs : S ∈ trials) :=
    trial G W S I E P root (mem_powersetCard.mp hs).1 roots cover
  have sum := sum_le_sum one
  have left : (∑ S ∈ trials, S.card) = trials.card * s := by
    calc
      _ = ∑ _ ∈ trials, s := sum_congr rfl (fun S hs => (mem_powersetCard.mp hs).2)
      _ = _ := by simp
  have rearrange : (∑ S ∈ trials, (I.filter fun i => active (E i) (P i) S).card) =
      ∑ i ∈ I, cost W.card s (E i).card (P i).card := by
    calc
      _ = ∑ i ∈ I, (trials.filter (active (E i) (P i))).card := by
        simp only [card_filter]
        rw [sum_comm]
      _ = _ := sum_congr rfl (fun i hi => active_count s (shape i hi).1 (shape i hi).2.1 (shape i hi).2.2)
  rw [left,sum_add_distrib,rearrange] at sum
  simpa [trials] using sum

end Erdos151.GlobalSampling
