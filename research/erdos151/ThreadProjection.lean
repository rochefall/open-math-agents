import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Push

/-! Exact elimination of two-triangle spokes on a path or cycle in a vertex link.
Every rim bit is fixed during the reconstruction. -/

namespace Erdos151.ThreadProjection

def Split (a r b : Bool) : Prop := ¬ (a = r ∧ b = r)

def Ext (a : Bool) : List Bool → Bool → Prop
  | [], b => a = b
  | r :: rs, b => ∃ m, Split a r m ∧ Ext m rs b

def Bad (a : Bool) : List Bool → Bool → Prop
  | [], b => b = !a
  | r :: rs, b => r = a ∧ Bad (!a) rs b

/-- At most one initial bit can be forbidden, even after fixing the final bit. -/
theorem initial_choice (rs : List Bool) (b : Bool) : ¬ (Bad false rs b ∧ Bad true rs b) := by
  cases rs with
  | nil => cases b <;> simp [Bad]
  | cons r rs => cases r <;> simp [Bad]

/-- Exact projection with both terminal spokes prescribed. -/
theorem extend_iff (rs : List Bool) (a b : Bool) : Ext a rs b ↔ ¬ Bad a rs b := by
  induction rs generalizing a with
  | nil => cases a <;> cases b <;> simp [Ext, Bad]
  | cons r rs ih =>
    simp only [Ext, Bad, ih]
    have available := initial_choice rs b
    cases a <;> cases r <;> simp_all [Split, Bool.exists_bool] <;> tauto

/-- The signed literals for the rim and terminal, with initial switching bit p. -/
def signed (p : Bool) : List Bool → Bool → List Bool
  | [], b => [if p then b else !b]
  | r :: rs, b => (r ^^ p) :: signed (!p) rs b

theorem signed_bad (rs : List Bool) (a p b : Bool) :
    Bad (a ^^ p) rs b ↔ ∀ v ∈ signed p rs b, v = a := by
  induction rs generalizing p with
  | nil => cases a <;> cases p <;> cases b <;> simp [Bad, signed]
  | cons r rs ih =>
    simp only [Bad, signed, List.forall_mem_cons]
    have flip : (!(a ^^ p)) = (a ^^ !p) := by cases a <;> cases p <;> rfl
    rw [flip, ih]
    have head : (r = (a ^^ p)) ↔ ((r ^^ p) = a) := by
      cases a <;> cases r <;> cases p <;> decide
    rw [head]

/-- All unpinned paths with at least two edges project to a signed NAE row
of width at least four when endpoints are different variables. -/
theorem signed_projection (rs : List Bool) (a b : Bool) :
    Ext a rs b ↔ ∃ v ∈ signed false rs b, v ≠ a := by
  rw [extend_iff]
  have h := signed_bad rs a false b
  simp only [Bool.xor_false] at h
  rw [h]
  push Not
  rfl

theorem signed_length (rs : List Bool) (p b : Bool) :
    (signed p rs b).length = rs.length + 1 := by
  induction rs generalizing p with
  | nil => simp [signed]
  | cons r rs ih => simp [signed, ih]

/-- Equal rims suffice for arbitrary pins on a two-edge gap. -/
theorem equal_pair_extension (r a b : Bool) : Ext a [r, r] b := by
  cases r <;> cases a <;> cases b <;> simp [extend_iff, Bad]

/-- Oppositely pinned two-edge paths on the same rims force their equality. -/
theorem paired_gap_iff (r s : Bool) :
    (Ext false [r, s] true ∧ Ext true [r, s] false) ↔ r = s := by
  cases r <;> cases s <;> simp [extend_iff, Bad]

end Erdos151.ThreadProjection
