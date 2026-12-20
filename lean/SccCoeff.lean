import SccDeep

/-! Entries of linear maps are indexed by target edge, then source edge. -/
namespace Scc
open Module LinearMap
open scoped Classical BigOperators
noncomputable section
variable {E : Type} [Fintype E]

def atom (j : E) : E → ℚ := Pi.single j 1

def coeff (A : Op E) (i j : E) := A (atom j) i

def hit (A : Op E) (i j : E) := 0 < coeff A i j

def Positive (A : Op E) := ∀ i j, 0 ≤ coeff A i j

theorem action (A : Op E) (x : E → ℚ) (i : E) :
    A x i = ∑ j, x j * coeff A i j := by
  have hx : ∑ j, x j • atom j = x := by
    ext k
    simp [Finset.sum_apply, atom, Pi.single_apply]
  simpa [Finset.sum_apply, coeff] using (congrArg (fun z => A z i) hx).symm

theorem Positive.follows {A : Op E} (ha : Positive A) :
    Follows A (hit A) := by
  intro x i hx
  rw [action A x i]
  refine Finset.sum_eq_zero ?_
  intro j _
  by_cases h : 0 < coeff A i j
  · rw [hx j h, zero_mul]
  · rw [le_antisymm (not_lt.mp h) (ha i j), mul_zero]

theorem action_off {A : Op E} (ha : Positive A) {i : E}
    (x : E → ℚ) (h : x ∈ precSpace (hit A) i) :
    A x i = x i * coeff A i i := by
  rw [action A x i]
  refine Finset.sum_eq_single_of_mem i (Finset.mem_univ _) ?_
  intro j _ hne
  by_cases hh : 0 < coeff A i j
  · rw [h j hh (Ne.symm hne), zero_mul]
  · rw [le_antisymm (not_lt.mp hh) (ha i j), mul_zero]

theorem Positive.act {A : Op E} (ha : Positive A)
    {x : E → ℚ} (hx : ∀ j, 0 ≤ x j) (i : E) : 0 ≤ A x i := by
  rw [action]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hx j) (ha i j)

theorem Positive.entry {A : Op E} (ha : Positive A)
    {x : E → ℚ} (hx : ∀ j, 0 ≤ x j) (i j : E) :
    x j * coeff A i j ≤ A x i := by
  rw [action]
  exact Finset.single_le_sum (f := fun k => x k * coeff A i k)
    (fun k _ => mul_nonneg (hx k) (ha i k)) (Finset.mem_univ j)

theorem Positive.mul {A B : Op E} (ha : Positive A) (hb : Positive B) :
    Positive (A * B) := by
  intro i j
  exact ha.act (x := B (atom j)) (fun k => hb k j) i

end
end Scc
#print axioms Scc.action
#print axioms Scc.Positive.follows
#print axioms Scc.action_off
#print axioms Scc.Positive.act
#print axioms Scc.Positive.entry
#print axioms Scc.Positive.mul
