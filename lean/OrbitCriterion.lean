import OrbitMain
import OrbitReverse
import OrbitBlocks
/-! The decision criterion directly in terms of the word-complexity difference.
Here complexity X n counts words of length n+1. -/
open Set
namespace OrbitPeel

def flipWord {n : ℕ} (w : Fin (n+1) → Bool) : Fin (n+1) → Bool :=
  fun i => w i.rev

theorem rev_complexity_le {X : Space} (hi : Inv X) (n : ℕ) :
    complexity (revTape '' X) n ≤ complexity X n := by
  classical
  have sub : factors (revTape '' X) n ⊆ (factors X n).image flipWord := by
    intro w hw
    simp only [factors,Finset.mem_filter,Finset.mem_univ,true_and] at hw
    obtain ⟨_,⟨x,hx,rfl⟩,rfl⟩ := hw
    apply Finset.mem_image.mpr
    refine ⟨view n (shift (n:ℤ) x) 0,?_,?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,_,hi hx _,rfl⟩
    funext i
    simp only [flipWord,view,shift,revTape,Fin.val_rev]
    congr 1
    omega
  exact le_trans (Finset.card_le_card sub) Finset.card_image_le

theorem rev_complexity {X : Space} (hi : Inv X) (n : ℕ) :
    complexity (revTape '' X) n = complexity X n := by
  apply le_antisymm (rev_complexity_le hi n)
  have hh := rev_complexity_le (rev_inv hi) n
  have he : revTape ∘ revTape = id := by
    funext x i
    simp [revTape]
  rwa [Set.image_image,← Function.comp_def,he,Set.image_id] at hh

theorem branching_criterion {X : Space} (hc : IsClosed X) (hi : Inv X)
    {N : ℕ → ℕ} (hs : StrictMono N) {b : ℕ}
    (hg : ∀ k, complexity X (N k+1) ≤ complexity X (N k) + b) :
    X.Countable ↔ ¬Diamonds (towers X N) ∧ ¬Diamonds (towers (revTape '' X) N) := by
  apply two_sided hc hi hs (thin_growth hi hg)
  apply thin_growth (rev_inv hi)
  intro k
  rw [rev_complexity hi,rev_complexity hi]
  exact hg k

theorem bounded_levels {p : ℕ → ℕ} {b : ℕ}
    (h : ∀ a, ∃ n ≥ a, p n ≤ b*(n+1)) :
    ∀ a, ∃ n ≥ a, p (n+1) ≤ p n + b := by
  intro a
  by_contra! hh
  have large (i : ℕ) : (b+1)*i ≤ p (a+i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ,← Nat.add_assoc a i 1]
      have g := hh (a+i) (by omega)
      omega
  obtain ⟨n,hn,hp⟩ := h (a+b*(a+1)+1)
  let i := n-a
  have he : n = a+i := by dsimp [i]; omega
  rw [he,show a+i+1 = a+1+i by omega,Nat.mul_add] at hp
  have ha := large i
  rw [Nat.add_mul,one_mul] at ha
  dsimp [i] at *
  omega

end OrbitPeel

#print axioms OrbitPeel.rev_complexity_le
#print axioms OrbitPeel.rev_complexity
#print axioms OrbitPeel.branching_criterion
#print axioms OrbitPeel.bounded_levels
