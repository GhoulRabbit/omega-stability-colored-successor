import SccCoeff
import SccColumns

namespace Scc
open Module LinearMap
open scoped Classical
noncomputable section
variable {E : Type} [Fintype E]

theorem step {A B : Op E} (ha : Positive A) (hb : Positive B) {i j k : E}
    (hik : hit A i k) (hkj : hit B k j) : hit (A * B) i j := by
  exact lt_of_lt_of_le (mul_pos hkj hik)
    (ha.entry (x := B (atom j)) (fun l => hb l j) i k)

theorem factor {A B : Op E} (ha : Positive A) (hb : Positive B) {i j : E}
    (h : hit (A * B) i j) : ∃ k, hit A i k ∧ hit B k j := by
  by_contra! h0
  have hz : A (B (atom j)) i = 0 := by
    apply ha.follows
    intro k hk
    exact le_antisymm (not_lt.mp (h0 k hk)) (hb k j)
  exact (ne_of_gt h) hz

def LeftAbs (A B : Op E) :=
  ∀ ⦃i j k⦄, hit A i j → hit B j k → hit B i k

def RightAbs (B A : Op E) :=
  ∀ ⦃i j k⦄, hit B i j → hit A j k → hit B i k

def UnitLoops (A : Op E) := ∀ i, hit A i i → coeff A i i = 1

theorem left_image {A B : Op E} (ha : Positive A)
    (h : LeftAbs A B) (n : ℕ) {v : E → ℚ} {j : E}
    (h0 : ∀ i, ¬hit B i j → v i = 0) :
    ∀ i, ¬hit B i j → (A ^ n) v i = 0 := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    intro i hi
    rw [pow_succ', Module.End.mul_apply]
    apply ha.follows
    intro k hk
    exact ih k (fun hkj => hi (h hk hkj))

theorem follow_comp {A B : Op E} (ha : Positive A) (hb : Positive B)
    (h : LeftAbs A B) (n : ℕ) : Follows (A^n * B) (hit B) := by
  induction n with
  | zero => simpa using hb.follows
  | succ n ih =>
    intro x i h0
    rw [pow_succ', mul_assoc, Module.End.mul_apply]
    apply ha.follows
    intro j hj
    exact ih x j fun k hk => h0 k (h hj hk)

theorem exact_comp {A B : Op E} (ha : Positive A) (hb : Positive B)
    (hu : UnitLoops A) (hv : UnitLoops B) (ht : Thin (hit B))
    (h : LeftAbs A B) (hg : RightAbs B A)
    (hl : ∀ i, hit B i i → hit A i i) (n : ℕ) :
    Accurate (A^n * B) (hit B) := by
  intro x i hi h0
  induction n with
  | zero =>
    rw [pow_zero, one_mul, action_off hb x h0, hv i hi, mul_one]
  | succ n ih =>
    rw [pow_succ', mul_assoc, Module.End.mul_apply]
    suffices hx : (A^n * B) x ∈ precSpace (hit A) i by
      rw [action_off ha _ hx, hu i (hl i hi), mul_one, ih]
    intro j hij hne
    apply follow_comp ha hb h n
    intro k hjk
    apply h0 k (h hij hjk)
    rintro rfl
    exact hne (ht.anti (hg hi hij) hjk)

theorem loop_lift {A B : Op E} (ha : Positive A) (hb : Positive B)
    (ht : Thin (hit B)) (hg : RightAbs B A)
    (hf : ∀ i, hit B i i → hit (A * B) i i) :
    ∀ i, hit B i i → hit A i i := by
  intro i hi
  obtain ⟨j,hij,hji⟩ := factor ha hb (hf i hi)
  obtain rfl := ht.anti (hg hi hij) hji
  exact hij

end
end Scc
#print axioms Scc.step
#print axioms Scc.factor
#print axioms Scc.left_image
#print axioms Scc.follow_comp
#print axioms Scc.exact_comp
#print axioms Scc.loop_lift
