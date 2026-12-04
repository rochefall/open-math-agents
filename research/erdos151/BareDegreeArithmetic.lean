import Mathlib.Data.Int.Basic

/-! Integer certificates for maximum bare degree two and for bare matchings.
The exchange inequalities and Ramsey witness graph inputs have separate proofs. -/

namespace Erdos151.BareDegreeArithmetic

/-- Lower bounds on the independence number of triangle-free graphs on m vertices. -/
def ramseyLower (m : ℤ) : ℤ :=
  if 18 ≤ m then 6 else if 14 ≤ m then 5 else if 9 ≤ m then 4
  else if 6 ≤ m then 3 else if 3 ≤ m then 2 else if 1 ≤ m then 1 else 0

/-- The data of one of the three possibilities for a maximum neighborhood. -/
def neighborhood (mode : Fin 3) : ℤ := if mode.val = 0 then 0 else 1

def bareCenter (mode : Fin 3) : ℤ := if mode.val = 2 then 1 else 0

/-- Relaxed upper bound on the number of nonclean edges of S. -/
def budget (n m r : ℤ) (mode : Fin 3) (g l : ℤ) : ℤ :=
  let j := neighborhood mode
  let a := bareCenter mode
  m * (m-1+j) + r*m + g+l - 4*(n-m) - j*(m-4) - j*a

/-- Relaxed upper bound on the number of all edges of S. -/
def maxEdges (n m r : ℤ) (mode : Fin 3) (g l : ℤ) : ℤ :=
  budget n m r mode g l + (m-g)/2

/-- Lower bound on the number of remaining vertices with no bare contact to S. -/
def minOutside (n m r : ℤ) (mode : Fin 3) : ℤ :=
  n - (r+1)*m - neighborhood mode * (1 - bareCenter mode)

/-- Maximum number of remaining pages per S-edge. The stronger option uses
Cauchy-Schwarz on the reciprocal closed degrees of S. -/
def pageCap (m e : ℤ) (mode : Fin 3) (strong : Bool) : ℤ :=
  let a := if strong then max (ramseyLower m) ((m*m + m + 2*e-1)/(m+2*e))
           else ramseyLower m
  m-a-neighborhood mode*(1-bareCenter mode)

def possible (n m r : ℤ) (mode : Fin 3) (g l : ℤ) (strong : Bool) : Prop :=
  let e := maxEdges n m r mode g l
  0 ≤ budget n m r mode g l ∧
    2 * minOutside n m r mode ≤
      e * pageCap m e mode strong + min e ((m-g)*(m-g)/4)

instance (n m r : ℤ) (mode : Fin 3) (g l : ℤ) (strong : Bool) :
    Decidable (possible n m r mode g l strong) := by
  unfold possible
  infer_instance

/-- Indices 1 through 16 are maximum allowable orders for bare degree two. -/
def twoLimit (m : Fin 17) : ℤ :=
  [0,2,5,8,12,16,20,25,30,36,42,49,56,64,72,81,90][m.val]!

def witness (m : Fin 17) : ℤ :=
  [0,2,5,8,13,16,21,26,35,38,45,52,57,64,72,81,91][m.val]!

/-- Degree-two bounds at the first order past each claimed threshold. For
m<4 the fourth-degree count alone suffices. The other cases relax l to g. -/
theorem two_range : ∀ m : Fin 17, 1 ≤ m.val →
    let M : ℤ := m.val
    let n := twoLimit m + 1
    twoLimit m ≤ witness m ∧
      (if m.val < 4 then M*M + 4*M < 4*(n-M)
       else ∀ mode : Fin 3, ∀ g : Fin 17, g.val ≤ m.val →
         ¬ possible n M 2 mode g.val g.val false) := by
  decide

/-- At order 100 only the two full-neighborhood rows with all 17 clean
leaves remain, and their available pages are insufficient for three
S-edges per remaining outside vertex. -/
theorem order_100 : ∀ mode : Fin 3, ∀ g l : Fin 18, l.val ≤ g.val →
    possible 100 17 2 mode g.val l.val true →
      l.val = 17 ∧
      let e := maxEdges 100 17 2 mode g.val l.val
      let p := pageCap 17 e mode true
      let z := minOutside 100 17 2 mode
      ((mode.val=1 ∧ e=12 ∧ p=8 ∧ z=48) ∨
       (mode.val=2 ∧ e=11 ∧ p=9 ∧ z=49)) ∧ e*p < 3*z := by
  decide

/-- At and above the next Ramsey witness threshold the matching count
already rules out m=18. -/
theorem matching_106 : ∀ mode : Fin 3, ∀ g : Fin 19,
    ¬ possible 106 18 1 mode g.val g.val false := by
  decide

/-- The fourth-degree bound alone rules out all smaller m at order 106,
even if the arbitrary-shaped bare graph has eighteen crossing vertices. -/
theorem small_matching_106 : ∀ m : Fin 18,
    let M : ℤ := m.val
    M*M + 54 < 4*(106-M) := by
  decide

/-- Independent witness orders for m from five through twelve suffice for
maximum bare degree three, with m up to four handled by the book-three theorem. -/
def threeWitness (m : Fin 13) : ℤ :=
  [0,0,0,0,0,17,22,27,35,38,45,52,60][m.val]!

theorem three_range : ∀ m : Fin 13, 5 ≤ m.val →
    ∀ mode : Fin 3, ∀ g : Fin 13, g.val ≤ m.val →
      ¬ possible (threeWitness m+1) m.val 3 mode g.val g.val true := by
  decide

end Erdos151.BareDegreeArithmetic
