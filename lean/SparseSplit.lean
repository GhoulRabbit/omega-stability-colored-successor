import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

/-! One branching vertex per coordinate fixes every finite projection count. -/
namespace SparseTape
open Finset
open scoped Classical
noncomputable section
variable {X : Type}

def record (p : X → ℕ → Prop) (I : Finset ℕ) (x : X) :=
  I.filter (p x)

def patterns (p : X → ℕ → Prop) (I : Finset ℕ) :=
  I.powerset.filter fun J => ∃ x, record p I x = J

def SingleSplit (p : X → ℕ → Prop) :=
  ∀ t, ∃ u v, p u t ∧ ¬p v t ∧
    (∀ i < t, p v i ↔ p u i) ∧
    ∀ x, p x t → ∀ i < t, p x i ↔ p u i

theorem mem_patterns {p : X → ℕ → Prop} {I J : Finset ℕ} :
    J ∈ patterns p I ↔ ∃ x, record p I x = J := by
  rw [patterns, mem_filter]
  refine ⟨fun h => h.2, ?_⟩
  rintro ⟨x,rfl⟩
  exact ⟨mem_powerset.mpr (filter_subset _ _),x,rfl⟩

theorem pattern_step {p : X → ℕ → Prop} (h : SingleSplit p) {I : Finset ℕ} {t : ℕ}
    (ht : ∀ j ∈ I, j < t) :
    ∃ J, J ∉ patterns p I ∧ patterns p (insert t I) = insert J (patterns p I) := by
  obtain ⟨u,v,hu,hv,he,hw⟩ := h t
  let J := insert t (record p I u)
  have eqrec : ∀ x, (∀ i < t, p x i ↔ p u i) → record p I x = record p I u := by
    intro x hx
    exact filter_congr fun i hi => hx i (ht i hi)
  refine ⟨J, ?_, ?_⟩
  · intro hJ
    obtain ⟨x,hx⟩ := mem_patterns.mp hJ
    have : t ∈ record p I x := by rw [hx]; exact mem_insert_self _ _
    exact (lt_irrefl _) (ht t (mem_filter.mp this).1)
  ext A
  rw [mem_patterns, mem_insert, mem_patterns]
  constructor
  · rintro ⟨x,rfl⟩
    by_cases hx : p x t
    · left
      have e := eqrec x (hw x hx)
      unfold record at e
      simp [J,record,filter_insert,hx,e]
    · right
      exact ⟨x,by simp [record,filter_insert,hx]⟩
  · rintro (rfl | ⟨x,rfl⟩)
    · exact ⟨u, by simp [J,record,filter_insert,hu]⟩
    · by_cases hx : p x t
      · refine ⟨v,?_⟩
        rw [eqrec x (hw x hx), ← eqrec v he]
        simp [record, filter_insert,hv]
      · exact ⟨x, by simp [record, filter_insert,hx]⟩

theorem pattern_count {p : X → ℕ → Prop} (h : SingleSplit p) (I : Finset ℕ) :
    (patterns p I).card = I.card + 1 := by
  induction I using Finset.induction_on_max with
  | h0 =>
    obtain ⟨x,-⟩ := h 0
    have hs : patterns p ∅ = {∅} := by
      ext A
      rw [mem_patterns, mem_singleton]
      constructor
      · rintro ⟨a,rfl⟩
        simp [record]
      · rintro rfl
        exact ⟨x,by simp [record]⟩
    simp [hs]
  | step t I ht ih =>
    obtain ⟨J,hJ,hp⟩ := pattern_step h ht
    have hn : t ∉ I := fun hm => (lt_irrefl _) (ht t hm)
    rw [hp, card_insert_of_not_mem hJ, ih, card_insert_of_not_mem hn]

end
end SparseTape
#print axioms SparseTape.mem_patterns
#print axioms SparseTape.pattern_step
#print axioms SparseTape.pattern_count
