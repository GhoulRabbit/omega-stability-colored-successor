import SccBasis

namespace Scc
open LinearMap
open scoped Classical
noncomputable section
variable {E : Type} [Fintype E]

structure Same (A B : Op E) : Prop where
  one : ∀ i j, hit A i j ↔ hit B i j
  two : ∀ i j, doubled A i j ↔ doubled B i j

structure Below (A B : Op E) : Prop where
  left : Same (A * B) B
  right : Same (B * A) B

theorem Below.absL {A B : Op E} (h : Below A B)
    (ha : Positive A) (hb : Positive B) : LeftAbs A B := by
  intro i j k hij hjk
  exact (h.left.one i k).mp (step ha hb hij hjk)

theorem Below.absR {A B : Op E} (h : Below A B)
    (ha : Positive A) (hb : Positive B) : RightAbs B A := by
  intro i j k hij hjk
  exact (h.right.one i k).mp (step hb ha hij hjk)

def Quiet (A : Op E) := ∀ i, ¬doubled A i i

theorem read_unit {p : E → List E} (h : Quiet (readPaths p)) :
    UnitLoops (readPaths p) := by
  intro i hi
  have hn := h i
  rw [doubled, read_coeff] at hn
  rw [hit, read_coeff] at hi
  have hlt : ¬ 2 ≤ (p i).count i := by exact_mod_cast hn
  have hgt : 0 < (p i).count i := by exact_mod_cast hi
  rw [read_coeff, show (p i).count i = 1 by omega, Nat.cast_one]

theorem quiet_thin {A : Op E} (ha : Positive A) (hc : Counts A)
    (he : Same (A * A) A) (h : Quiet A) :
    Thin (hit A) := by
  have ht : LeftAbs A A := (Below.absL ⟨he, he⟩ ha ha)
  refine ⟨fun hij hjk => ht hij hjk,?_⟩
  intro i j hij hji
  by_contra hne
  have hii := ht hij hji
  apply h i
  apply (he.two i i).mp
  change 2 ≤ A (A (atom i)) i
  rw [action]
  let l := fun k => A (atom i) k * coeff A i k
  calc
    (2 : ℚ) = 1 + 1 := one_add_one_eq_two.symm
    _ ≤ ∑ k ∈ ({i,j} : Finset E), l k := by
      rw [Finset.sum_pair hne]
      apply add_le_add
      · exact one_le_mul_of_one_le_of_one_le (hc i i hii) (hc i i hii)
      · exact one_le_mul_of_one_le_of_one_le (hc j i hji) (hc i j hij)
    _ ≤ ∑ k, l k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun k _ _ => mul_nonneg (ha k i) (ha i k))

end
end Scc
#print axioms Scc.Below.absL
#print axioms Scc.Below.absR
#print axioms Scc.read_unit
#print axioms Scc.quiet_thin
