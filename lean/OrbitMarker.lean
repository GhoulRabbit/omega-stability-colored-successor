import OrbitWindow
/-! Isolation of one point of an orbit closure gives a word unique in time. -/
open Set Topology
namespace OrbitPeel

def Match (x y : Tape) (K : ℕ) (t : ℤ) : Prop :=
  ∀ i : ℤ, -(K:ℤ) ≤ i → i ≤ K → x i = y (i+t)

def Marker (x : Tape) (K : ℕ) : Prop := ∀ t, Match x x K t → t = 0

theorem match_mono {x y : Tape} {K L : ℕ} {t : ℤ} (h : Match x y K t) (hL : L ≤ K) :
    Match x y L t := fun i h₁ h₂ => h i (by omega) (by omega)

theorem period_finite {x : Tape} (p : ℤ) (hp : 0 < p) (hf : shift p x = x) :
    (orb x).Finite := by
  have hn : shift (-p) x = x := by
    apply Eq.trans (congrArg (shift (-p)) hf.symm)
    simp
  have mult : ∀ k : ℤ, shift (k*p) x = x := by
    intro k
    induction k using Int.induction_on with
    | hz => simp
    | hp i ih => rw [add_mul,one_mul,← shift_add,hf,ih]
    | hn i ih => rw [sub_mul,one_mul,sub_eq_add_neg,← shift_add,hn,ih]
  apply ((Set.finite_Ico (0:ℤ) p).image (fun t => shift t x)).subset
  rintro _ ⟨t,rfl⟩
  refine ⟨t%p,⟨Int.emod_nonneg t (by omega),Int.emod_lt_of_pos t hp⟩,?_⟩
  change shift (t%p) x = shift t x
  calc
    shift (t%p) x = shift (t%p) (shift (t/p*p) x) := by rw [mult]
    _ = shift t x := by rw [shift_add,Int.emod_def,mul_comm (t / p) p,sub_add_cancel]

theorem free_time {x : Tape} (ha : (orb x).Infinite) {p : ℤ} (hp : shift p x = x) :
    p = 0 := by
  rcases lt_trichotomy p 0 with h|h|h
  · have hn : shift (-p) x = x := by
      apply Eq.trans (congrArg (shift (-p)) hp.symm)
      simp
    exact (ha (period_finite _ (by omega) hn)).elim
  · exact h
  · exact (ha (period_finite _ h hp)).elim

theorem marker_exists {X : Space} (hc : IsClosed X) (hi : Inv X) (h : X.Countable)
    {x : Tape} (hx : x ∈ X) (ha : (orb x).Infinite) : ∃ K, Marker x K := by
  have hs := closure_minimal (orb_sub hi hx) hc
  obtain ⟨y,hy,w,hw,hu⟩ := isolate isClosed_closure (h.mono hs)
    ⟨x,subset_closure (self_orb x)⟩
  obtain ⟨z,hz,⟨t,ht⟩⟩ := mem_closure_iff.mp hy _ (cyl_clopen w).2 hw
  change shift t x = z at ht
  subst z
  obtain ⟨K,hK⟩ := (w.image (fun p => (p.1 + t).natAbs)).exists_le
  refine ⟨K,?_⟩
  intro q hq
  have hh : shift t (shift q x) ∈ cyl w := by
    intro p hp
    have hb := hK _ (Finset.mem_image_of_mem (fun a : ℤ × Bool => (a.1+t).natAbs) hp)
    change (p.1+t).natAbs ≤ K at hb
    exact (hq (p.1+t) (by omega) (by omega)).symm.trans (hz p hp)
  have he : shift t (shift q x) = shift t x := hu
    ⟨hh,subset_closure (orb_trans (show shift t (shift q x) ∈ orb (shift q x) from ⟨t,rfl⟩)
      (show shift q x ∈ orb x from ⟨q,rfl⟩))⟩ ⟨hz,subset_closure ⟨t,rfl⟩⟩
  apply free_time ha
  simpa using congrArg (shift (-t)) he

theorem exclude_other {x y : Tape} {K : ℕ} (m : Marker x K) (hn : orb x ≠ orb y) :
    ∃ R : ℕ, ∀ t, Match x y R t → Match y x R (-t) → False := by
  by_cases he : ∃ u, Match x y K u
  · obtain ⟨u,hu⟩ := he
    have hne : x ≠ shift u y := fun heq => hn (orb_eq ⟨u,heq.symm⟩)
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
    refine ⟨K + u.natAbs + j.natAbs, ?_⟩
    intro t hf hb
    have heq : u-t = 0 := by
      apply m
      intro i hi hi'
      rw [hu i hi hi',hb (i+u) (by omega) (by omega)]
      congr 1
      omega
    have ht : t = u := by omega
    subst t
    exact hj (hf j (by omega) (by omega))
  · exact ⟨K,fun t ht _ => he ⟨t,ht⟩⟩

end OrbitPeel

#print axioms OrbitPeel.match_mono
#print axioms OrbitPeel.period_finite
#print axioms OrbitPeel.free_time
#print axioms OrbitPeel.marker_exists
#print axioms OrbitPeel.exclude_other
