import Mathlib.Tactic.NormNum

namespace CentralFibre

def subsets : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, a::as => (subsets k as).map (a::·) ++ subsets (k+1) as

def fibre (cols : List Nat) (k y : Nat) : Nat :=
  (subsets k cols).countP (fun cells => cells.sum == y)

/-- Base 8 per coordinate, with each selected coordinate at most 4. -/
def exampleColumns : List Nat := [73, 513, 520, 64, 9, 9, 576, 576]

theorem example_weights :
    fibre exampleColumns 4 1170 = 2 ∧
    fibre exampleColumns 4 1171 = 4 ∧
    fibre exampleColumns 4 1169 = 4 := by decide

theorem central_autocorrelation_bound (pairs : List (Int × Int)) :
    2 * (pairs.map (fun p => p.1*p.2)).sum ≤
      (pairs.map (fun p => p.1*p.1)).sum + (pairs.map (fun p => p.2*p.2)).sum := by
  induction pairs with
  | nil => simp
  | cons p tail ih =>
    obtain ⟨x,y⟩ := p
    have h : 0 ≤ (x-y)*(x-y) := by
      by_cases hp : 0 ≤ x-y
      · exact Int.mul_nonneg hp hp
      · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    simp only [List.map_cons, List.sum_cons]
    rw [Int.mul_add]
    have localBound : 2*(x*y) ≤ x*x+y*y := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x] at h
      omega
    omega

#print axioms example_weights
#print axioms central_autocorrelation_bound

end CentralFibre

