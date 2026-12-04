import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.NatFactorial

/-! The complete finite table for the unrestricted order-40 core bridge. -/

namespace Erdos151.CoreBridgeArithmetic
open Finset

/-- Upper bound on R(3,t) for the only arguments used by the exchange. -/
def smallRamsey (t : ℕ) : ℕ := if t≤1 then 1 else if t=2 then 3 else 6

theorem charge_zero : ∀ c : Fin 3, ∀ g : Fin 2, c.val+g.val≤1 →
    2*c.val+4*g.val+smallRamsey (2-c.val-g.val)≤5 := by decide

theorem charge_one : ∀ c : Fin 3, ∀ g : Fin 2, c.val+g.val≤2 →
    2*c.val+4*g.val+smallRamsey (3-c.val-g.val)≤7 := by decide

/-- The fourth-degree budget at the three possible local rows. -/
theorem edge_caps (n e : ℤ) (hn : 30≤n) :
    (4*e≤2*(9*8-4*(n-8)-(8-4)+8)+8*6 → e≤6) ∧
    (4*e≤2*(9*9-4*(n-9)-(9-4)+9)+9*4 → e≤9) ∧
    (4*e≤2*(9*9-4*(n-9)-(9-4)+8)+8*4 → e≤8) := by omega

/-- Integrate the Bernoulli neighbor event to 1 or, for a matched vertex,
to 1/2. `e` is the row's upper bound on link size; all rows have 2*e>D. -/
def contribution (D E j : ℕ) (matched : Bool) : ℚ :=
  let ij := if j=0 then 1 else if j=1 then D else if j=2 then D.choose 2-E
            else D.choose 3+1-(D-2)*E
  let tail : ℚ := if matched then
    (∑ i ∈ range (D+2), if j<i then (Nat.choose (D+1) i : ℚ) else 0) / 2^(D+1)
    else 1
  (ij : ℚ) * tail / (((D+1)*D.choose j : ℕ) : ℚ)

def priority (D E : ℕ) (m : Bool) : ℚ := ∑ j ∈ range 4, contribution D E j m

/-- These are the exact lower margins, not rounded decimal approximations. -/
theorem three_margins :
    30*priority 8 6 false-9=43/28 ∧
    30*priority 9 9 false-9=1/28 ∧
    30*priority 8 8 true-9=497/3072 := by
  norm_num [priority, contribution, Finset.sum_range_succ, Nat.choose]

/-- At least three exterior vertices are anticomplete to the eight-set
when the core has at most 29 vertices and their total crossing cost is eight. -/
theorem exterior_three (n c touched : ℕ) (hn : 40≤n) (hc : c≤29) (ht : touched≤8) :
    3≤n-c-touched := by omega

end Erdos151.CoreBridgeArithmetic
