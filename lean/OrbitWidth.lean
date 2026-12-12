import OrbitPaths
/-! Linear width from the number of right special factors. -/
open Set
namespace OrbitPeel

def thin (X : Space) (N : ℕ → ℕ) (b : ℕ) : Prop :=
  ∀ k, ∃ F : Finset (Fin (N k+1) → Bool), F.card ≤ b ∧ ∀ w, special X (N k) w → w ∈ F

noncomputable def tagged (n : ℕ) (v : (Fin (n+1) → Bool) × Bool) : ℕ :=
  number (n+1) (Fin.cases v.2 v.1)

theorem tagged_eq (n : ℕ) (x : Tape) (a : ℤ) :
    tagged n (view n x a,x (a+1)) = tag n x a := by
  unfold tagged tag
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [view]
  · simp only [Fin.cases_succ,view,Fin.val_succ,Nat.cast_add,Nat.cast_one]
    congr 1
    omega

theorem width_bound {X : Space} (hi : Inv X) {N : ℕ → ℕ} (hm : Monotone N)
    {b : ℕ} (hb : thin X N b) : narrow (towers X N) (b*2) := by
  classical
  intro k
  obtain ⟨F,hF,hall⟩ := hb k
  refine ⟨(F ×ˢ (Finset.univ : Finset Bool)).image (tagged (N k)),?_,?_⟩
  · apply le_trans Finset.card_image_le
    rw [Finset.card_product]
    simpa using Nat.mul_le_mul_right 2 hF
  · intro p hp
    obtain ⟨x,hx⟩ := occupied hi hm hp k
    apply Finset.mem_image.mpr
    refine ⟨(view (N k) x (-(offset p k:ℤ)),x (-(offset p k:ℤ)+1)),?_,?_⟩
    · exact Finset.mem_product.mpr ⟨hall _ hx.2.1.1,Finset.mem_univ _⟩
    · exact (tagged_eq _ _ _).trans hx.2.2

end OrbitPeel

#print axioms OrbitPeel.tagged_eq
#print axioms OrbitPeel.width_bound
