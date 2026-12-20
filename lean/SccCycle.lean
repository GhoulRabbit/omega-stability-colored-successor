import SccWalk

namespace Scc
open Module LinearMap
open scoped Classical
noncomputable section
variable {E V : Type}

theorem two_visits {p : List E} {b : E} (h : 2 ≤ p.count b) :
    ∃ r q t, p = r ++ ((b :: q) ++ b :: t) := by
  induction p with
  | nil => simp at h
  | cons a p ih =>
    by_cases he : a = b
    · subst a
      rw [List.count_cons_self] at h
      obtain ⟨q,t,rfl⟩ := List.append_of_mem
        (show b ∈ p from List.count_pos_iff.mp (by omega))
      exact ⟨[],q,t,rfl⟩
    · rw [List.count_cons_of_ne he] at h
      obtain ⟨r,q,t,rfl⟩ := ih h
      exact ⟨a::r,q,t,rfl⟩

namespace Graph
variable (G : Graph E V) [Fintype E]

theorem cycle_segment {p : List E} {x y : V} {b : E}
    (hp : G.Walk x p y) (h : 2 ≤ p.count b) :
    ∃ z : E → ℚ, G.boundary z = 0 ∧ 0 < z b ∧ (∀ i, 0 ≤ z i) ∧
      ∀ i, i ∉ p → z i = 0 := by
  obtain ⟨r,q,t,rfl⟩ := two_visits h
  obtain ⟨u,_,hrest⟩ := G.cut hp
  obtain ⟨v,hq,ht⟩ := G.cut (p := b :: q) hrest
  have hu : u = G.src b := hq.1
  have hv : v = G.src b := ht.1
  refine ⟨weight (b::q), ?_, ?_, ?_, ?_⟩
  · rw [G.flux hq, hu, hv, sub_self]
  · have hb : 0 < (b::q).count b := by simp
    unfold weight
    exact_mod_cast hb
  · intro i
    exact Nat.cast_nonneg _
  · intro i hi
    have hn : i ∉ (b :: q) := fun hh =>
      hi (List.mem_append_right r (List.mem_append_left _ hh))
    simp [weight, List.count_eq_zero.mpr hn]

theorem cycle_column {u : E → List E} {g : V → V} (hu : G.Maps g u)
    {b : E} (hc : doubled (readPaths u) b b) :
    ∃ z : E → ℚ, G.boundary z = 0 ∧ 0 < z b ∧ (∀ i, 0 ≤ z i) ∧
      ∀ i, ¬hit (readPaths u) i b → z i = 0 := by
  rw [doubled, read_coeff] at hc
  have h : 2 ≤ (u b).count b := by exact_mod_cast hc
  obtain ⟨z,hz,hb,hn,h0⟩ := G.cycle_segment (hu b) h
  refine ⟨z,hz,hb,hn,?_⟩
  intro i hi
  apply h0
  intro hk
  apply hi
  rw [hit, read_coeff]
  exact_mod_cast (List.count_pos_iff.mpr hk)

end Graph

theorem propagate [Fintype E] {A : Op E} (ha : Positive A)
    {v : E → ℚ} (h0 : ∀ i, 0 ≤ v i) {b : E}
    (hv : 0 < v b) (hh : hit A b b) (n : ℕ) :
    (∀ i, 0 ≤ (A ^ n) v i) ∧ 0 < (A ^ n) v b := by
  induction n with
  | zero => simpa using And.intro h0 hv
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact ⟨ha.act ih.1, lt_of_lt_of_le (mul_pos ih.2 hh) (ha.entry ih.1 b b)⟩

end
end Scc
#print axioms Scc.two_visits
#print axioms Scc.Graph.cycle_segment
#print axioms Scc.Graph.cycle_column
#print axioms Scc.propagate
