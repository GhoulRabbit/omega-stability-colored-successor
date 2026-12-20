import Mathlib.Data.Nat.Find
import Mathlib.Order.Basic

/-! The finite number of changes and the tests on late intervals.
The order is oriented from a factor to a containing block. -/
namespace Scc

structure Costs (A : Type) (b : ℕ) where
  step : A → A → Prop
  trans : ∀ {x y z}, step x y → step y z → step x z
  thin : A → Prop
  q : A → ℕ
  start : ∀ y, ∃ x, thin x ∧ step x y
  range : ∀ x, thin x → 1 ≤ q x ∧ q x ≤ b
  drop : ∀ {x y z}, thin x → ¬ thin y → thin z → step x y → step y z → q z < q x

namespace Costs
variable {A : Type} {b : ℕ} (C : Costs A b)

inductive Run : ℕ → A → Prop where
  | init {x} : C.thin x → Run 0 x
  | next {n x y} : Run n x → C.step x y → (C.thin x ↔ ¬ C.thin y) → Run (n+1) y


theorem accounting {n x} (h : C.Run n x) :
    (C.thin x ∧ n % 2 = 0 ∧ n + 2 * C.q x ≤ 2 * b) ∨
    (¬ C.thin x ∧ n % 2 = 1 ∧ ∃ y, C.thin y ∧ C.step y x ∧
        n + 2 * C.q y ≤ 2 * b + 1) := by
  induction h with
  | @init x ht =>
    have hle := C.range x ht
    exact Or.inl ⟨ht,rfl,by omega⟩
  | @next n x y _ hs he ih =>
    rcases ih with ⟨ht,hm,hl⟩ | ⟨ht,hm,z,hz,hzx,hl⟩
    · exact Or.inr ⟨he.mp ht,by omega,x,ht,hs,by omega⟩
    · have hy : C.thin y := by
        by_contra hn
        exact ht (he.mpr hn)
      have := C.drop hz ht hy hzx hs
      exact Or.inl ⟨hy,by omega,by omega⟩


theorem parity {n x} (h : C.Run n x) :
    n < 2 * b ∧ (C.thin x ↔ n % 2 = 0) := by
  rcases C.accounting h with ⟨ht,hm,hl⟩ | ⟨ht,hm,z,hz,_,hl⟩
  · have := C.range x ht
    exact ⟨by omega,iff_of_true ht hm⟩
  · have := C.range z hz
    exact ⟨by omega,iff_of_false ht (by omega)⟩

theorem exists_run (x : A) : ∃ n, C.Run n x := by
  by_cases ht : C.thin x
  · exact ⟨0,.init ht⟩
  obtain ⟨u,hu,hs⟩ := C.start x
  exact ⟨1,.next (.init hu) hs (iff_of_true hu ht)⟩

open scoped Classical
noncomputable def level (x : A) : ℕ :=
  Nat.findGreatest (fun n => C.Run n x) (2 * b)


theorem realized (x : A) : C.Run (C.level x) x := by
  obtain ⟨n,hn⟩ := C.exists_run x
  exact Nat.findGreatest_spec (P := fun k => C.Run k x)
    (C.parity hn).1.le hn

theorem bound (x : A) :
    C.level x < 2 * b ∧ (C.thin x ↔ C.level x % 2 = 0) :=
  C.parity (C.realized x)

theorem largest {n x} (h : C.Run n x) : n ≤ C.level x :=
  Nat.le_findGreatest (P := fun k => C.Run k x) (C.parity h).1.le h


theorem extend {n x y} (h : C.Run n x) (hs : C.step x y) :
    ∃ k, n ≤ k ∧ C.Run k y := by
  by_cases ht : C.thin x ↔ C.thin y
  · refine ⟨n,le_rfl,?_⟩
    cases h with
    | init h0 => exact .init (ht.mp h0)
    | next hh h1 h2 =>
      exact .next hh (C.trans h1 hs) (h2.trans (not_congr ht))
  · have ha : C.thin x ↔ ¬ C.thin y := by
      by_cases hx : C.thin x
      · exact iff_of_true hx (fun hy => ht (iff_of_true hx hy))
      · exact iff_of_false hx (fun hy => ht (iff_of_false hx hy))
    exact ⟨n+1,Nat.le_succ n,.next h hs ha⟩


theorem monotone {x y} (hs : C.step x y) : C.level x ≤ C.level y := by
  obtain ⟨n,hn,hr⟩ := C.extend (C.realized x) hs
  exact hn.trans (C.largest hr)

/-- A block is none if it is not idempotent. -/
def late (block : ℕ → ℕ → Option A) (j : ℕ) : Prop :=
  ∀ N, ∃ l r x, N ≤ l ∧ l < r ∧ block l r = some x ∧ j ≤ C.level x

theorem test (block : ℕ → ℕ → Option A)
    (nest : ∀ {a l r d x y}, a ≤ l → l < r → r ≤ d →
       block l r = some x → block a d = some y → C.step x y)
    (u : ℕ → ℕ) (inc : ∀ i j, i < j → u i < u j)
    (F : A) (h : ∀ i j, i < j → block (u i) (u j) = some F)
    (j : ℕ) : C.late block j ↔ j ≤ C.level F := by
  have hu : ∀ n, n ≤ u n := by
    intro n
    induction n with
    | zero => omega
    | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (inc n _ (Nat.lt_succ_self n)))
  constructor
  · intro hj
    obtain ⟨l,r,x,hl,hr,hx,hj⟩ := hj (u 0)
    exact hj.trans (C.monotone (nest hl hr (hu r) hx (h 0 r (by omega))))
  · exact fun hj n => ⟨u n,u (n+1),F,hu n,inc _ _ (by omega),h _ _ (by omega),hj⟩

end Costs
end Scc

#print axioms Scc.Costs.accounting
#print axioms Scc.Costs.parity
#print axioms Scc.Costs.exists_run
#print axioms Scc.Costs.realized
#print axioms Scc.Costs.bound
#print axioms Scc.Costs.largest
#print axioms Scc.Costs.extend
#print axioms Scc.Costs.monotone
#print axioms Scc.Costs.test
