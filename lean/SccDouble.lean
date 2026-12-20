import SccProduct

namespace Scc
open Module LinearMap
open scoped Classical
noncomputable section
variable {E : Type} [Fintype E]

/-- A marked strongly connected set contains an outer return. -/
theorem recurrent_in_class {A U : Op E} (ha : Positive A) (hu : Positive U)
    (ht : Thin (hit A)) (hr : RightAbs U A)
    (hf : ∀ i j, hit U i j → hit (A * U) i j) {a : E} (h : hit U a a) :
    ∃ b, hit A b b ∧ hit U a b ∧ hit U b a := by
  let v := fun i => if hit U a i ∧ hit U i a then (1 : ℚ) else 0
  have hn : v ≠ 0 := by
    intro hz
    have := congrFun hz a
    simp [v,h] at this
  obtain ⟨b,hb,h0⟩ := ht.source _ hn
  obtain ⟨hab,hba⟩ : hit U a b ∧ hit U b a := by
    by_contra hn'
    exact hb (by simp [v,hn'])
  refine ⟨b, ?_,hab,hba⟩
  obtain ⟨k,hbk,hka⟩ := factor ha hu (hf b a hba)
  by_cases he : b = k
  · exact he.symm ▸ hbk
  · have hz := h0 k hbk he
    simp [v,hr hab hbk,hka] at hz

def Counts (A : Op E) := ∀ i j, hit A i j → 1 ≤ coeff A i j

def doubled (A : Op E) (i j : E) := 2 ≤ coeff A i j

theorem double_left {A B : Op E} (ha : Positive A) (hb : Positive B)
    (hn : Counts B) {i j k : E} (hik : doubled A i k) (hkj : hit B k j) :
    doubled (A * B) i j := by
  have hk := hn k j hkj
  refine le_trans ?_ (ha.entry (x := B (atom j)) (fun l => hb l j) i k)
  exact le_trans hik (le_mul_of_one_le_left (ha i k) hk)

theorem double_right {A B : Op E} (ha : Positive A) (hb : Positive B)
    (hn : Counts A) {i j k : E} (hik : hit A i k) (hkj : doubled B k j) :
    doubled (A * B) i j := by
  refine le_trans ?_ (ha.entry (x := B (atom j)) (fun l => hb l j) i k)
  exact le_trans hkj (le_mul_of_one_le_right (hb k j) (hn i k hik))

theorem double_reach {U : Op E} (hu : Positive U) (hc : Counts U)
    (hs : ∀ i j, doubled (U * U) i j → doubled U i j)
    {a b : E} (hd : doubled U a a) (hab : hit U a b) (hba : hit U b a) :
    doubled U b b := by
  have hx := hs a b (double_left hu hu hc hd hab)
  exact hs b b (double_right hu hu hc hba hx)

theorem double_excludes {U B : Op E} (hu : Positive U) (hb : Positive B)
    (hc : Counts U) (hc' : Counts B) (hl : UnitLoops B)
    (hs : ∀ i j, doubled (U * U) i j → doubled U i j)
    (hm : ∀ i j, doubled (U * B) i j → doubled B i j)
    {b d : E} (h : doubled U b b) (hd : hit B d d) (hbd : hit B b d) :
    ¬hit U d b := by
  intro hdb
  have hx := hs d b (double_right hu hu hc hdb h)
  have hy : 2 ≤ coeff B d d := hm d d (double_left hu hb hc' hx hbd)
  rw [hl d hd] at hy
  exact (not_le.mpr one_lt_two) hy

end
end Scc
#print axioms Scc.recurrent_in_class
#print axioms Scc.double_left
#print axioms Scc.double_right
#print axioms Scc.double_reach
#print axioms Scc.double_excludes
