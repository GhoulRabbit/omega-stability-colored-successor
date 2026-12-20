import SparseSplit

namespace SparseTape
open scoped Classical
noncomputable section
variable {X : Type}

structure Schedule (X : Type) where
  bit : X → ℕ → Bool
  ref : ℕ → X
  len : ℕ → ℕ
  order : Monotone len
  distinct : ∀ {s t}, s < t → len s = len t →
      ∃ i < len s, bit (ref s) i ≠ bit (ref t) i
  both : ∀ t b, ∃ x, (∀ j < len t, bit x j = bit (ref t) j) ∧ bit x (len t) = b
  covers : ∀ x y n, (∀ i < n, bit x i = bit y i) → bit x n ≠ bit y n →
      ∃ t, len t = n ∧ ∀ i < n, bit x i = bit (ref t) i

namespace Schedule
variable (S : Schedule X)

def right (x : X) (t : ℕ) : Prop :=
  (∀ j < S.len t, S.bit x j = S.bit (S.ref t) j) ∧ S.bit x (S.len t) = true

theorem old_choices {x y : X} {t : ℕ}
    (hx : ∀ j < S.len t, S.bit x j = S.bit (S.ref t) j)
    (hy : ∀ j < S.len t, S.bit y j = S.bit (S.ref t) j)
    {s : ℕ} (hs : s < t) : S.right x s → S.right y s := by
  rintro ⟨h0,h1⟩
  obtain hlt | he := (S.order hs.le).lt_or_eq
  · have eq : ∀ j < S.len t, S.bit y j = S.bit x j :=
      fun j hj => (hy j hj).trans (hx j hj).symm
    exact ⟨fun j hj => (eq j (lt_trans hj hlt)).trans (h0 j hj),
      (eq _ hlt).trans h1⟩
  obtain ⟨j,hj,hne⟩ := S.distinct hs he
  exact (hne ((h0 j hj).symm.trans (hx j (hj.trans_le he.le)))).elim

theorem single : SingleSplit S.right := by
  intro t
  obtain ⟨u,hu,hu'⟩ := S.both t true
  obtain ⟨v,hv,hv'⟩ := S.both t false
  refine ⟨u,v,⟨hu,hu'⟩, fun h => ?_,?_,?_⟩
  · exact Bool.false_ne_true (hv'.symm.trans h.2)
  · exact fun _ hi => ⟨S.old_choices hv hu hi, S.old_choices hu hv hi⟩
  · exact fun _ h _ hi => ⟨S.old_choices h.1 hu hi, S.old_choices hu h.1 hi⟩

theorem faithful (hinj : Function.Injective S.bit) : Function.Injective S.right := by
  intro x y he
  apply hinj
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra hn
    obtain ⟨t,ht,hx⟩ := S.covers x y n ih hn
    have hxy := congrFun he t
    have hy : ∀ i < n, S.bit y i = S.bit (S.ref t) i :=
      fun i hi => (ih i hi).symm.trans (hx i hi)
    have iff' : S.bit x n = true ↔ S.bit y n = true := by
      unfold right at hxy
      rw [ht] at hxy
      constructor
      · intro h
        exact (Eq.mp hxy ⟨hx,h⟩).2
      · intro h
        exact (Eq.mpr hxy ⟨hy,h⟩).2
    cases hx' : S.bit x n <;> cases hy' : S.bit y n <;>
      simp [hx',hy'] at hn iff'

theorem count (I : Finset ℕ) :
    (patterns S.right I).card = I.card + 1 := pattern_count S.single I

end Schedule
end
end SparseTape
#print axioms SparseTape.Schedule.old_choices
#print axioms SparseTape.Schedule.single
#print axioms SparseTape.Schedule.faithful
#print axioms SparseTape.Schedule.count
