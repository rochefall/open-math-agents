import OMAStatements.S_mo_475391

/-! A shorter proof of the registered orbit-maximum theorem. -/

open OMA.S_mo_475391

private theorem perm_le_sorted {α : Type*} [LinearOrder α]
    {xs ys : List α} (hp : xs.Perm ys) (hs : ys.SortedGE) : xs ≤ ys := by
  induction ys generalizing xs with
  | nil => exact hp.eq_nil.le
  | cons y ys ih =>
    cases xs with
    | nil => exact le_of_lt List.Lex.nil
    | cons x xs =>
      obtain ⟨hy, ht⟩ := List.pairwise_cons.mp hs.pairwise
      have hxy : x ≤ y :=
        (List.mem_cons.mp (hp.mem_iff.mp List.mem_cons_self)).elim le_of_eq (hy x)
      rcases hxy.lt_or_eq with h | rfl
      · exact le_of_lt (List.Lex.rel h)
      · exact List.cons_le_cons _ (ih hp.cons_inv ht.sortedGE)

theorem OMA.solution : type_of% @OMA.S_mo_475391.main := by
  intro m n A
  constructor
  · intro ρ σ
    refine (perm_le_sorted
      ((ρ.ofFn_comp_perm (rowWord A σ)).trans
        ((descendingRows A σ).ofFn_comp_perm (rowWord A σ)).symm)
      ?_).trans ?_
    · apply Antitone.sortedGE_ofFn
      exact Tuple.monotone_sort fun i => OrderDual.toDual (rowWord A σ i)
    · exact Finset.le_max' _ _ (by
        simp
        exact ⟨σ, rfl⟩)
  · obtain ⟨σ, _, h⟩ := Finset.mem_image.mp
      (Finset.max'_mem _ (Finset.univ_nonempty.image (bestForColumns A)))
    exact ⟨descendingRows A σ, σ, h.symm⟩
