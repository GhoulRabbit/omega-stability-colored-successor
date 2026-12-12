import OrbitDiagram
/-! A route admits infinitely many disjoint finite alternatives exactly on
the uncountable side of the bounded-width criterion. -/
open Set Filter Topology
namespace OrbitPeel

theorem paths_closed (G : Diagram) : IsClosed (paths G) := by
  let R := {z : Node | G.root z}
  let A := fun i => {z : Node × Node | G.step i z.1.1 z.2}
  have he : paths G = (fun p : Route => p 0) ⁻¹' R ∩
      ⋂ i, (fun p : Route => (p i,p (i+1))) ⁻¹' A i := by
    ext p
    simp [R,A,paths]
  rw [he]
  exact ((isClosed_discrete R).preimage (continuous_apply 0)).inter
    (isClosed_iInter fun i => (isClosed_discrete (A i)).preimage
      ((continuous_apply i).prodMk (continuous_apply (i+1))))

theorem prefix_basis {U : Set Route} {p : Route} (ho : IsOpen U) (hp : p ∈ U) :
    ∃ n : ℕ, ∀ q : Route, (∀ i ≤ n, p i = q i) → q ∈ U := by
  obtain ⟨F,_,hv,hsub⟩ := isOpen_pi_iff.mp ho p hp
  obtain ⟨n,hn⟩ := F.exists_le
  refine ⟨n,?_⟩
  intro q hq
  apply hsub
  intro i hi
  rw [← hq i (hn i hi)]
  exact (hv i hi).2

theorem vary {G : Diagram} {p : Route} (h : ∀ n, ¬ Rigid G p n)
    {r : Route} (hr : r ∈ paths G) (ht : StableTail p r) (n : ℕ) :
    ∃ s ∈ paths G, StableTail p s ∧ r ≠ s ∧ ∀ i ≤ n, r i = s i := by
  obtain ⟨k,hk⟩ := ht
  let b := max n k
  have hs := h b
  unfold Rigid at hs
  push_neg at hs
  obtain ⟨q,hq,he,⟨m,hm⟩,hne⟩ := hs
  have hb : p b = r b := hk _ (le_max_right _ _)
  have hh : r b = q b := hb.symm.trans (he _ le_rfl)
  refine ⟨splice r q b,splice_mem hq hr (congrArg Prod.fst hh),⟨max (b+1) m,?_⟩,?_,?_⟩
  · intro i hi
    simp [splice,show ¬ i ≤ b by omega,hm i (by omega)]
  · intro e
    apply hne
    funext i
    by_cases hi : i ≤ b
    · exact he i hi
    · have hu := congrFun e i
      rw [splice,if_neg hi] at hu
      exact (hk i (le_trans (le_max_right n k) (le_of_not_ge hi))).trans hu
  · intro i hi
    simp [splice,show i ≤ b from le_trans hi (le_max_left n k)]

theorem many_paths {G : Diagram} (hd : Diamonds G) : ¬ (paths G).Countable := by
  classical
  letI := TopologicalSpace.upgradeIsCompletelyMetrizable Route
  rintro hc
  obtain ⟨p,hp,hr⟩ := hd
  let B := {q ∈ paths G | StableTail p q}
  have hsub : closure B ⊆ paths G := closure_minimal (fun _ h => h.1) (paths_closed G)
  have hn : (closure B).Nonempty := ⟨p,subset_closure ⟨hp,0,fun _ _ => rfl⟩⟩
  have hf : Perfect (closure B) := by
    refine ⟨isClosed_closure,preperfect_iff_nhds.mpr ?_⟩
    intro x hx U hU
    obtain ⟨V,hv,ho,hxv⟩ := mem_nhds_iff.mp hU
    obtain ⟨r,hrv,hbr⟩ := mem_closure_iff.mp hx V ho hxv
    by_cases h : r = x
    · subst r
      obtain ⟨n,hi⟩ := prefix_basis ho hrv
      obtain ⟨s,hs,ht,he,ha⟩ := vary hr hbr.1 hbr.2 n
      exact ⟨s,⟨hv (hi s ha),subset_closure ⟨hs,ht⟩⟩,he.symm⟩
    · exact ⟨r,⟨hv hrv,subset_closure hbr⟩,h⟩
  obtain ⟨f,hf',_,hinj⟩ := hf.exists_nat_bool_injection hn
  have hh : (Set.range f).Countable := hc.mono (hf'.trans hsub)
  have e : (univ : Set (ℕ → Bool)) = f ⁻¹' range f := by ext x; simp
  have hc' : Countable (ℕ → Bool) :=
    Set.countable_univ_iff.mp (e.symm ▸ (hh.preimage hinj : (f ⁻¹' range f).Countable))
  obtain ⟨g,hg⟩ := Countable.exists_injective_nat (ℕ → Bool)
  let b : Set ℕ → (ℕ → Bool) := fun A i => decide (i ∈ A)
  have hb : Function.Injective b := by
    intro A B hAB
    ext i
    simpa [b] using congrFun hAB i
  exact Function.cantor_injective (g ∘ b) (hg.comp hb)

theorem diagram_criterion {G : Diagram} {w : ℕ} (hw : narrow G w) :
    (paths G).Countable ↔ ¬ Diamonds G :=
  ⟨fun h d => many_paths d h, countable_no_diamonds hw⟩

end OrbitPeel

#print axioms OrbitPeel.paths_closed
#print axioms OrbitPeel.prefix_basis
#print axioms OrbitPeel.vary
#print axioms OrbitPeel.many_paths
#print axioms OrbitPeel.diagram_criterion
