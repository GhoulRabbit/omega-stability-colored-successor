import SccOrder

/-! A triangular support bounds the dimension surviving all iterates. -/
namespace Scc
open Module LinearMap
open scoped Classical
noncomputable section
variable {E : Type} [Fintype E]

def precSpace (R : E → E → Prop) (i : E) : Submodule ℚ (E → ℚ) where
  carrier := {x | ∀ j, R i j → i ≠ j → x j = 0}
  add_mem' := by
    intro x y hx hy j h k
    simp only [Pi.add_apply, hx j h k, hy j h k, add_zero]
  zero_mem' := by intro j _ _; rfl
  smul_mem' := by
    intro a x hx j h k
    simp only [Pi.smul_apply, hx j h k, smul_zero]

def Follows (A : Op E) (R : E → E → Prop) :=
  ∀ (x : E → ℚ) i, (∀ j, R i j → x j = 0) → A x i = 0

theorem preimage_deep (A : Op E) (K : Submodule ℚ (E → ℚ))
    (hK : ∀ x ∈ K, A x ∈ K) (v : E → ℚ) (hv : v ∈ deep A) (hvk : v ∈ K) :
    ∃ z ∈ K, A z = v := by
  let W := deep A ⊓ K
  have hW : ∀ x ∈ W, A x ∈ W := fun x h => ⟨deep_closed A x h.1,hK x h.2⟩
  let g : W →ₗ[ℚ] W := A.restrict hW
  have hg : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply deep_zero A _ ((deep A).sub_mem x.property.1 y.property.1)
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg Subtype.val h)
  obtain ⟨z,hz⟩ := LinearMap.surjective_of_injective hg ⟨v,hv,hvk⟩
  exact ⟨z,z.property.2,congrArg Subtype.val hz⟩

theorem Thin.detect {R : E → E → Prop} (h : Thin R) {A : Op E}
    (hA : Follows A R) {v : E → ℚ} (hv : v ∈ deep A) (hne : v ≠ 0) :
    ∃ i : Loops R, v i.val ≠ 0 := by
  obtain ⟨i,hi,h0⟩ := h.source v hne
  have hK : ∀ z ∈ precSpace R i, A z ∈ precSpace R i := by
    intro z hz j hij hne'
    apply hA z j
    intro k hjk
    apply hz k (h.trans hij hjk)
    rintro rfl
    exact hne' (h.anti hij hjk)
  obtain ⟨z,hz,rfl⟩ := preimage_deep A (precSpace R i) hK v hv h0
  have hself : R i i := by
    by_contra hn
    refine hi (hA z i ?_)
    intro j hij
    exact hz j hij (by rintro rfl; exact hn hij)
  exact ⟨⟨i,hself⟩,hi⟩

theorem Thin.bound {R : E → E → Prop} (h : Thin R) {A : Op E}
    (hA : Follows A R) :
    finrank ℚ (deep A) ≤ Fintype.card (Loops R) := by
  let g : deep A →ₗ[ℚ] (Loops R → ℚ) :=
    { toFun := fun v i => v.val i.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    apply sub_eq_zero.mp
    by_contra hn
    obtain ⟨i,hi⟩ := h.detect hA ((deep A).sub_mem x.property y.property) hn
    exact hi (sub_eq_zero.mpr (congrFun hxy i))
  simpa only [Module.finrank_pi] using finrank_le_finrank_of_injective hi
end
end Scc
#print axioms Scc.preimage_deep
#print axioms Scc.Thin.detect
#print axioms Scc.Thin.bound
