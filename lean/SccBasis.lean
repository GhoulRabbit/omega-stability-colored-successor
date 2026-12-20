import SccDouble

/-! Linear extension and edge multiplicities. -/
namespace Scc
open Module LinearMap
open scoped Classical
noncomputable section
variable {E V : Type} [Fintype E]

def onBasis (w : E → V → ℚ) : (E → ℚ) →ₗ[ℚ] (V → ℚ) where
  toFun x := ∑ e, x e • w e
  map_add' := by
    intro x y
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro a x
    simp [Finset.smul_sum, smul_smul]

theorem on_atom (w : E → V → ℚ) (e : E) : onBasis w (atom e) = w e := by
  change ∑ k, (atom e) k • w k = _
  simp [atom, Pi.single_apply, ite_smul]

theorem op_ext {P Q : (E → ℚ) →ₗ[ℚ] (V → ℚ)}
    (h : ∀ i, P (atom i) = Q (atom i)) : P = Q := by
  apply LinearMap.ext
  intro x
  have hx : ∑ j, x j • atom j = x := by
    ext k
    simp [Finset.sum_apply, atom, Pi.single_apply]
  rw [← hx]
  simp only [map_sum, map_smul, h]

def weight (p : List E) : E → ℚ := fun i => (p.count i : ℚ)

def readPaths (p : E → List E) : Op E := onBasis fun e => weight (p e)

theorem read_atom (p : E → List E) (e : E) :
    readPaths p (atom e) = weight (p e) := on_atom _ _

theorem read_coeff (p : E → List E) (i j : E) :
    coeff (readPaths p) i j = ((p j).count i : ℚ) := by
  rw [coeff, read_atom]
  rfl

theorem read_pos (p : E → List E) : Positive (readPaths p) := by
  intro i j
  rw [read_coeff]
  exact Nat.cast_nonneg _

theorem read_counts (p : E → List E) : Counts (readPaths p) := by
  intro i j
  rw [hit, read_coeff]
  intro h
  have : 1 ≤ (p j).count i := Nat.succ_le_of_lt (by exact_mod_cast h)
  exact_mod_cast this

omit [Fintype E] in
theorem cons_weight (e : E) (p : List E) : weight (e::p) = atom e + weight p := by
  funext i
  by_cases h : e = i
  · subst i
    simp [weight, atom, add_comm]
  · simp [weight, atom, List.count_cons, h, Ne.symm h, Pi.single_apply]

omit [Fintype E] in
theorem nil_weight : weight ([] : List E) = 0 := by
  funext i
  simp [weight]

end
end Scc
#print axioms Scc.on_atom
#print axioms Scc.op_ext
#print axioms Scc.read_atom
#print axioms Scc.read_coeff
#print axioms Scc.read_pos
#print axioms Scc.read_counts
#print axioms Scc.cons_weight
#print axioms Scc.nil_weight
