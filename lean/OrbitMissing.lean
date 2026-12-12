import OrbitPaths
/-! Missing a whole past of marks leaves only finitely many pasts at that scale. -/
open Set
namespace OrbitPeel

def blank (X : Space) (n : ℕ) : Space := {x ∈ X | ∀ i : ℕ, ¬mark X n x (-(i:ℤ))}

theorem forced_to_zero {X : Space} (hi : Inv X) {n : ℕ} {x y : Tape}
    (hx : x ∈ blank X n) (hy : y ∈ blank X n) {k : ℕ}
    (he : view n x (-(k:ℤ)) = view n y (-(k:ℤ))) :
    ∀ i ≤ k, past x i = past y i := by
  induction k with
  | zero =>
    intro i h
    have he' := view_iff.mp he 0 (Nat.zero_le _)
    have e : i = 0 := by omega
    simpa [e,past] using he'
  | succ k ih =>
    have hg := tag_of_next he (next_letter hi hx.1 hy.1 he (hx.2 _))
    have hh := view_le (m:=n) (tag_iff.mp hg) (Nat.le_succ n)
    rw [show -(↑(k+1):ℤ)+1 = -(k:ℤ) by omega] at hh
    intro i hi'
    rcases lt_or_eq_of_le hi' with h|h
    · exact ih hh i (by omega)
    · subst i
      simpa [past] using view_iff.mp he 0 (Nat.zero_le _)

theorem finitely_distinguished {A : Set (ℕ → Bool)} {α : Type} [Fintype α]
    (f : ℕ → ↥A → α) (h : ∀ k p q, f k p = f k q → ∀ i ≤ k, p.val i = q.val i) :
    A.Finite := by
  by_contra hi
  let e := Set.Infinite.natEmbedding A hi
  let p : Fin (Fintype.card α + 1) → ↥A := fun i => e i.val
  have hin : Function.Injective p := fun _ _ he => Fin.ext (e.injective he)
  have sep : ∀ z : Fin (Fintype.card α + 1) × Fin (Fintype.card α + 1),
      ∃ i, z.1 ≠ z.2 → (p z.1).val i ≠ (p z.2).val i := by
    rintro ⟨a,b⟩
    by_cases ha : a = b
    · exact ⟨0,fun h => (h ha).elim⟩
    obtain ⟨i,hi'⟩ := Function.ne_iff.mp
      (fun he => ha (hin (Subtype.ext he)) : (p a).val ≠ (p b).val)
    exact ⟨i,fun _ => hi'⟩
  choose j hj using sep
  obtain ⟨K,hK⟩ := (finite_range j).bddAbove
  have hf : Function.Injective (f K ∘ p) := by
    intro a b he
    exact Classical.byContradiction fun hn =>
      hj (a,b) hn (h K (p a) (p b) he _ (hK ⟨(a,b),rfl⟩))
  have bad := Fintype.card_le_of_injective _ hf
  rw [Fintype.card_fin] at bad
  omega

theorem blank_finite {X : Space} (hi : Inv X) (n : ℕ) :
    (past '' blank X n).Finite := by
  have hs : ∀ p : ↥(past '' blank X n), ∃ x ∈ blank X n, past x = p.val := fun p => p.property
  choose x hx he using hs
  apply finitely_distinguished (fun k p => view n (x p) (-(k:ℤ)))
  intro k p q hh
  rw [← he p,← he q]
  exact forced_to_zero hi (hx p) (hx q) hh

theorem closest {X : Space} {n : ℕ} {x : Tape}
    (h : ∃ i : ℕ, mark X n x (-(i:ℤ))) : ∃ d : ℕ, Span X n x (-(d:ℤ)) d := by
  classical
  let d := Nat.find h
  refine ⟨d,Nat.find_spec h,?_⟩
  intro i hi ho h'
  have hd : d-i < Nat.find h := by change d-i < d; omega
  apply Nat.find_min h hd
  rwa [show -(↑(d-i):ℤ) = -(d:ℤ)+i by omega]

end OrbitPeel

#print axioms OrbitPeel.forced_to_zero
#print axioms OrbitPeel.finitely_distinguished
#print axioms OrbitPeel.blank_finite
#print axioms OrbitPeel.closest
