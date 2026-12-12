import OrbitDecode
import OrbitWidth
import OrbitDiamonds
/-! Two one-sided counts give the full dichotomy. -/
open Set
namespace OrbitPeel

def revTape (x : Tape) : Tape := fun i => x (-i)

theorem rev_closed {X : Space} (hc : IsClosed X) : IsClosed (revTape '' X) := by
  have c : Continuous revTape := continuous_pi fun i => continuous_apply (-i)
  exact (hc.isCompact.image c).isClosed

theorem rev_inv {X : Space} (hi : Inv X) : Inv (revTape '' X) := by
  rintro _ ⟨x,hx,rfl⟩ t
  refine ⟨shift (-t) x,hi hx _,?_⟩
  funext i
  simp [shift,revTape,add_comm]

theorem past_pair : Function.Injective (fun x => (past x,past (revTape x))) := by
  intro x y h
  have h₁ : past x = past y := congrArg Prod.fst h
  have h₂ : past (revTape x) = past (revTape y) := congrArg Prod.snd h
  funext i
  by_cases hi : i ≤ 0
  · simpa [past,Int.toNat_of_nonneg (show 0 ≤ -i by omega)] using congrFun h₁ (-i).toNat
  · simpa [past,revTape,Int.toNat_of_nonneg (show 0 ≤ i by omega)] using congrFun h₂ i.toNat

theorem two_sided {X : Space} (hc : IsClosed X) (hi : Inv X)
    {N : ℕ → ℕ} (hs : StrictMono N) {b : ℕ} (h₁ : thin X N b)
    (h₂ : thin (revTape '' X) N b) :
    X.Countable ↔ ¬Diamonds (towers X N) ∧ ¬Diamonds (towers (revTape '' X) N) := by
  rw [← diagram_criterion (width_bound hi hs.monotone h₁),
    ← diagram_criterion (width_bound (rev_inv hi) hs.monotone h₂)]
  constructor
  · intro h
    exact ⟨paths_countable hc hi h hs.monotone,
      paths_countable (rev_closed hc) (rev_inv hi) (h.image _) hs.monotone⟩
  · rintro ⟨p,q⟩
    have h := (count_pasts hi hs p).prod (count_pasts (rev_inv hi) hs q)
    apply (h.preimage past_pair).mono
    intro x hx
    exact ⟨⟨x,hx,rfl⟩,⟨revTape x,⟨x,hx,rfl⟩,rfl⟩⟩

end OrbitPeel

#print axioms OrbitPeel.rev_closed
#print axioms OrbitPeel.rev_inv
#print axioms OrbitPeel.past_pair
#print axioms OrbitPeel.two_sided
