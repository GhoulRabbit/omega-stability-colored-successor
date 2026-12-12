import OrbitWindow
/-! Infinitude tests for the first topological derivative. -/
open Set Topology Filter
namespace OrbitPeel

def D (X : Space) : Space := {x | ∀ U ∈ 𝓝 x, (U ∩ X).Infinite}

theorem D_iff {x : Tape} {X : Space} :
    x ∈ D X ↔ ∀ w, x ∈ cyl w → (cyl w ∩ X).Infinite := by
  constructor
  · exact fun h w hw => h _ ((cyl_clopen w).2.mem_nhds hw)
  · intro h U hU
    obtain ⟨w,hw,sub⟩ := cyl_basis hU
    exact (h w hw).mono fun _ hy => ⟨sub hy.1,hy.2⟩

theorem closed_D (X : Space) : IsClosed (D X) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hn := mt D_iff.mpr hx
  push_neg at hn
  obtain ⟨w,hw,hf⟩ := hn
  exact mem_of_superset ((cyl_clopen w).2.mem_nhds hw)
    (fun _ hy h => hf (D_iff.mp h w hy))

theorem D_sub {X : Space} (hc : IsClosed X) : D X ⊆ X := by
  intro x hx
  by_contra hn
  have hh := hx _ (hc.isOpen_compl.mem_nhds hn)
  exact hh (by simp)

theorem D_inv {X : Space} (hi : Inv X) : Inv (D X) := by
  intro x hx t U hU hf
  have h := hx _ ((shift_cont t).continuousAt.preimage_mem_nhds hU)
  apply h
  apply (hf.image (shift (-t))).subset
  intro y hy
  exact ⟨shift t y, ⟨hy.1,hi hy.2 t⟩,by simp⟩

theorem countable_of_D {X : Space} (h : (D X).Countable) : X.Countable := by
  let F : Set Word := {w | (cyl w ∩ X).Finite}
  have hc : (⋃ w ∈ F, cyl w ∩ X).Countable :=
    (Set.to_countable F).biUnion (fun w hw => (show (cyl w ∩ X).Finite from hw).countable)
  apply (h.union hc).mono
  intro x hx
  by_cases hh : x ∈ D X
  · exact Or.inl hh
  have he := mt D_iff.mpr hh
  push_neg at he
  obtain ⟨w,hw,hf⟩ := he
  exact Or.inr (mem_biUnion (show w ∈ F from by simpa [F] using hf) ⟨hw,hx⟩)

theorem infinite_hit {A X : Space} (hc : IsCompact (A ∩ X)) (ho : IsOpen A) :
    (A ∩ X).Infinite ↔ (A ∩ D X).Nonempty := by
  constructor
  · intro h
    by_contra hn
    apply h
    apply hc.induction_on (p := fun s => s.Finite)
    · exact finite_empty
    · exact fun _ _ hs ht => ht.subset hs
    · exact fun _ _ hs ht => hs.union ht
    intro x hx
    have hg : x ∉ D X := fun hh => hn ⟨x,hx.1,hh⟩
    have he := mt D_iff.mpr hg
    push_neg at he
    obtain ⟨w,hw,hf⟩ := he
    have hfin : (cyl w ∩ X).Finite := by simpa using hf
    refine ⟨(A ∩ X) ∩ cyl w,inter_mem_nhdsWithin _ ((cyl_clopen w).2.mem_nhds hw),?_⟩
    exact hfin.subset (fun _ h' => ⟨h'.2,h'.1.2⟩)
  · rintro ⟨x,hx,hd⟩
    exact hd _ (ho.mem_nhds hx)
end OrbitPeel

#print axioms OrbitPeel.D_iff
#print axioms OrbitPeel.closed_D
#print axioms OrbitPeel.D_sub
#print axioms OrbitPeel.D_inv
#print axioms OrbitPeel.countable_of_D
#print axioms OrbitPeel.infinite_hit
