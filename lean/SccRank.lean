import SccColumns

/-! Count surviving loop columns, independent boundary values and a possible extra circulation. -/
namespace Scc
open Module LinearMap
open scoped Classical
noncomputable section
variable {E D : Type} [Fintype E] [Fintype D]

omit [Fintype E] in
theorem lift_coords {W : Submodule ℚ (E → ℚ)}
    {B : (E → ℚ) →ₗ[ℚ] (D → ℚ)}
    (hl : ∀ i : D, ∃ x ∈ W, B x = Pi.single i 1) :
    Function.Surjective (B.comp W.subtype) := by
  choose v hv hB using hl
  intro y
  refine ⟨∑ i, y i • (⟨v i, hv i⟩ : W), ?_⟩
  simp only [map_sum, map_smul, LinearMap.comp_apply, Submodule.subtype_apply, hB]
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

theorem rank_budget {S R : E → E → Prop} (hS : Thin S) (hR : Thin R)
    {A H : Op E} (ha : Follows A S) (hh : Accurate H R)
    (hs : range H ≤ deep A)
    {B : (E → ℚ) →ₗ[ℚ] (D → ℚ)}
    (hl : ∀ i : D, ∃ x ∈ deep A, B x = Pi.single i 1)
    (hb : ∀ x, B (H x) = 0) :
    Fintype.card (Loops R) + Fintype.card D ≤ Fintype.card (Loops S) ∧
    (∀ w ∈ deep A, B w = 0 → w ∉ range (H.comp (fill R)) →
      Fintype.card (Loops R) + Fintype.card D < Fintype.card (Loops S)) := by
  let W := deep A
  let f := B.comp W.subtype
  let g := H.comp (fill R)
  let t : (Loops R → ℚ) →ₗ[ℚ] W :=
    g.codRestrict W fun x => hs ⟨fill R x,rfl⟩
  have hi : Function.Injective t := by
    intro x y hxy
    exact (hR.columns hh) (congrArg Subtype.val hxy)
  have hk : range t ≤ ker f := by
    rintro _ ⟨x,rfl⟩
    exact hb (fill R x)

  have eqr : finrank ℚ (range t) = Fintype.card (Loops R) := by
    rw [LinearMap.finrank_range_of_inj hi, Module.finrank_pi]
  have eqf : finrank ℚ (range f) = Fintype.card D := by
    have hf : Function.Surjective f := lift_coords hl
    rw [LinearMap.range_eq_top.mpr hf, finrank_top, Module.finrank_pi]
  have dim := f.finrank_range_add_finrank_ker
  have bound : finrank ℚ W ≤ Fintype.card (Loops S) := hS.bound ha
  constructor
  · have := Submodule.finrank_mono hk
    omega
  intro w hw hz hne
  have hlt : range t < ker f := by
    refine lt_iff_le_not_le.mpr ⟨hk,?_⟩
    intro hle
    have hmem : (⟨w,hw⟩ : W) ∈ ker f := hz
    obtain ⟨x,hx⟩ := hle hmem
    exact hne ⟨x,congrArg Subtype.val hx⟩
  have := Submodule.finrank_lt_finrank_of_lt hlt
  omega

end
end Scc
#print axioms Scc.lift_coords
#print axioms Scc.rank_budget
