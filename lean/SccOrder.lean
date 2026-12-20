import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Push

/-! The support of a thin return has no nontrivial cycles. -/
namespace Scc
open Module LinearMap
open scoped Classical
noncomputable section
variable {E : Type} [Fintype E]

structure Thin (R : E → E → Prop) : Prop where
  trans : ∀ {i j k}, R i j → R j k → R i k
  anti : ∀ {i j}, R i j → R j i → i = j

abbrev Loops (R : E → E → Prop) := {i // R i i}

def down (R : E → E → Prop) (i : E) : Set E := {j | i = j ∨ R j i}

theorem Thin.source {R : E → E → Prop} (h : Thin R) (v : E → ℚ) (hv : v ≠ 0) :
    ∃ i, v i ≠ 0 ∧ ∀ j, R i j → i ≠ j → v j = 0 := by
  let s : Set E := {i | v i ≠ 0}
  have hn : s.Nonempty := by
    by_contra hm
    exact hv (funext fun i => by
      by_contra hi
      exact hm ⟨i,hi⟩)
  obtain ⟨i,hi,hmax⟩ :=
    Set.Finite.exists_maximal_wrt (down R) s (Set.toFinite s) hn
  refine ⟨i,hi,?_⟩
  intro j hij hne
  by_contra hj
  have hs : down R i ≤ down R j := by
    rintro k (rfl | hk)
    · exact Or.inr hij
    · exact Or.inr (h.trans hk hij)
  have hj' : j ∈ down R i := by
    rw [hmax j hj hs]
    exact Or.inl rfl
  rcases hj' with he | hji
  · exact hne he
  · exact hne (h.anti hij hji)

abbrev Op (E : Type) := Module.End ℚ (E → ℚ)

def deep (A : Op E) : Submodule ℚ (E → ℚ) :=
  range (A ^ finrank ℚ (E → ℚ))

omit [Fintype E] in
theorem deep_closed (A : Op E) (v : E → ℚ) (hv : v ∈ deep A) :
    A v ∈ deep A := by
  obtain ⟨x,rfl⟩ := hv
  exact ⟨A x, by rw [← Module.End.mul_apply, ← Module.End.mul_apply,
      ← pow_succ, ← pow_succ']⟩

theorem deep_zero (A : Op E) (v : E → ℚ) (hv : v ∈ deep A) (hz : A v = 0) :
    v = 0 := by
  obtain ⟨x,rfl⟩ := hv
  let n := finrank ℚ (E → ℚ)
  have h : x ∈ ker (A ^ (n+1)) := by
    rw [mem_ker, pow_succ', Module.End.mul_apply]
    exact hz
  exact (Module.End.ker_pow_le_ker_pow_finrank A (n+1)) h

end
end Scc
#print axioms Scc.Thin.source
#print axioms Scc.deep_closed
#print axioms Scc.deep_zero
