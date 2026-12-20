import SccDeep

/-! Triangular columns survive on loops. We can test membership in their span on a single row and its predecessors. -/
namespace Scc
open Module LinearMap
open scoped Classical
noncomputable section
variable {E : Type} [Fintype E]

def Accurate (H : Op E) (R : E → E → Prop) :=
  ∀ (x : E → ℚ) i, R i i → x ∈ precSpace R i → H x i = x i

def fill (R : E → E → Prop) : (Loops R → ℚ) →ₗ[ℚ] (E → ℚ) where
  toFun x i := if h : R i i then x ⟨i,h⟩ else 0
  map_add' := by
    intro x y
    ext i
    simp only [Pi.add_apply]
    split <;> simp
  map_smul' := by
    intro a x
    ext i
    simp only [Pi.smul_apply, RingHom.id_apply]
    split <;> simp

omit [Fintype E] in
theorem fill_apply (R : E → E → Prop) (x : Loops R → ℚ) (i : E) :
    fill R x i = if h : R i i then x ⟨i,h⟩ else 0 := rfl

omit [Fintype E] in
theorem fill_ne {R : E → E → Prop} {x : Loops R → ℚ} {i : E}
    (h : fill R x i ≠ 0) : R i i := by
  by_contra hn
  exact h (by simp [fill_apply, hn])

theorem Thin.columns {R : E → E → Prop} (h : Thin R) {H : Op E}
    (hh : Accurate H R) :
    Function.Injective (H.comp (fill R)) := by
  intro x y hxy
  by_contra hn
  have hv : fill R (x-y) ≠ 0 := by
    intro hz
    apply hn
    funext i
    have h' := congrFun hz i.val
    simpa [fill_apply,i.property,sub_eq_zero] using h'
  obtain ⟨i, hi, hpred⟩ := h.source _ hv
  have hz := hh (fill R (x-y)) i (fill_ne hi) hpred
  apply hi
  rw [← hz, map_sub, map_sub]
  exact congrFun (sub_eq_zero.mpr (show H (fill R x) = H (fill R y) from hxy)) i

theorem Thin.separate {R : E → E → Prop} (h : Thin R) {H : Op E}
    (hS : Follows H R) (hH : Accurate H R) {w : E → ℚ} {b : E}
    (hb : w b ≠ 0) (h0 : ∀ d, R d d → R b d → w d = 0) :
    w ∉ range (H.comp (fill R)) := by
  rintro ⟨x, hx⟩
  change H (fill R x) = w at hx
  let v := fun i => if R b i then fill R x i else (0 : ℚ)
  have hv : v ≠ 0 := by
    intro hv
    apply hb
    rw [← hx]
    refine hS _ _ ?_
    intro j hj
    simpa [v,hj] using congrFun hv j
  obtain ⟨d, hd, hpred⟩ := h.source _ hv
  have hbd : R b d := by
    by_contra hn
    exact hd (by simp [v,hn])
  have hn : fill R x d ≠ 0 := by simpa [v,hbd] using hd
  have hpre : fill R x ∈ precSpace R d := by
    intro j hj hne
    simpa [v,h.trans hbd hj] using hpred j hj hne
  apply hn
  rw [← hH _ d (fill_ne hn) hpre, hx]
  exact h0 d (fill_ne hn) hbd

end
end Scc
#print axioms Scc.fill_apply
#print axioms Scc.fill_ne
#print axioms Scc.Thin.columns
#print axioms Scc.Thin.separate
