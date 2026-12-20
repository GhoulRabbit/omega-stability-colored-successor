import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace SparseTape
open Finset
noncomputable section

def part (n g h : ℕ) : ℤ :=
  ((n + 2 - g : ℕ) : ℤ) + 2 * ((n + 1 - g : ℕ) : ℤ) -
    2 * ((n + 2 - (g+h) : ℕ) : ℤ)

def score (g : ℕ → ℕ) (n k : ℕ) : ℤ :=
  2 * (n : ℤ) + 3 + ∑ i ∈ range k, part n (g i) (g (i+1))

theorem early {n g h : ℕ} (a : g + h ≤ n + 2) (b : 1 ≤ h) :
    part (n+1) g h - part n g h = 1 := by
  unfold part
  omega

theorem late {n g h : ℕ} (a : g ≤ n + 2) (b : 1 ≤ h) :
    1 ≤ part (n+1) g h - part n g h ∧
    part (n+1) g h - part n g h ≤ 3 := by
  unfold part
  omega

theorem next_diff (g : ℕ → ℕ) (n k : ℕ) :
    score g (n+1) (k+1) - score g n (k+1) =
      (score g (n+1) k - score g n k) +
      (part (n+1) (g k) (g (k+1)) - part n (g k) (g (k+1))) := by
  simp only [score, sum_range_succ]
  omega

theorem early_all {g : ℕ → ℕ} (n k : ℕ) (hp : ∀ i, 1 ≤ g i)
    (h : ∀ i < k, g i + g (i+1) ≤ n+2) :
    score g (n+1) k - score g n k = 2 + (k : ℤ) := by
  induction k with
  | zero =>
    simp only [score, range_zero, sum_empty]
    omega
  | succ k ih =>
    rw [next_diff, ih (fun i hlt => h i (by omega)), early (h k (by omega)) (hp _)]
    omega

theorem score_difference {g : ℕ → ℕ} (n k : ℕ)
    (hp : ∀ i, 1 ≤ g i) (hg : ∀ i, g i + g (i+1) ≤ g (i+2))
    (hk : ∀ i < k, g i ≤ n+2) :
    2 + (k : ℤ) ≤ score g (n+1) k - score g n k ∧
    score g (n+1) k - score g n k ≤ 6 + (k : ℤ) := by
  cases k with
  | zero =>
    have := early_all (g := g) n 0 hp (fun i hi => by omega)
    omega
  | succ k =>
    have h₁ := late (hk k (by omega)) (hp (k+1))
    rw [next_diff]
    cases k with
    | zero =>
      have := early_all (g := g) n 0 hp (fun i hi => by omega)
      omega
    | succ k =>
      have h₂ := late (hk k (by omega)) (hp (k+1))
      have he := early_all (g := g) n k hp
        (fun i hi => (hg i).trans (hk (i+2) (by omega)))
      rw [next_diff,he]
      omega

theorem unused_gaps (g : ℕ → ℕ) (n k d : ℕ)
    (hk : ∀ i ≥ k, n+2 ≤ g i) :
    score g n (k+d) = score g n k := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, score, sum_range_succ]
    have h0 : part n (g (k+d)) (g (k+d+1)) = 0 := by
      have := hk (k+d) (by omega)
      unfold part
      omega
    rw [h0,add_zero]
    exact ih

end
end SparseTape
#print axioms SparseTape.early
#print axioms SparseTape.late
#print axioms SparseTape.next_diff
#print axioms SparseTape.early_all
#print axioms SparseTape.score_difference
#print axioms SparseTape.unused_gaps
