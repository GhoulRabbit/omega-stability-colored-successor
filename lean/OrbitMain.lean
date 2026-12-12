import OrbitEnds
import OrbitQuery
/-! A single list criterion for all finite lower linear slopes. -/
open Set
namespace OrbitPeel

theorem derivative_test {X : Space} (hc : IsClosed X) (hi : Inv X) :
    (∃ l, Test (lang X) [] l) ↔ (classes (D X)).Finite := by
  rw [finite_D_iff hc hi]
  exact exists_congr fun l => test_check X [] l

theorem countable_iff_test {X : Space} (hc : IsClosed X) (hi : Inv X)
    {b : ℕ} (hw : Weak X b) :
    X.Countable ↔ ∃ l, Test (lang X) [] l := by
  constructor
  · intro h
    rw [derivative_test hc hi]
    exact finite_derivative_classes hc hi (finite_long hc hi h hw)
  · rintro ⟨l,hl⟩
    exact sound hc hi ((test_check X [] l).mp hl)

theorem countable_iff_finite_long {X : Space} (hc : IsClosed X) (hi : Inv X)
    {b : ℕ} (hw : Weak X b) :
    X.Countable ↔ (longOrbits X).Finite := by
  constructor
  · exact fun h => finite_long hc hi h hw
  · intro hf
    exact countable_of_D (countable_classes (finite_derivative_classes hc hi hf).countable)

end OrbitPeel

#print axioms OrbitPeel.derivative_test
#print axioms OrbitPeel.countable_iff_test
#print axioms OrbitPeel.countable_iff_finite_long
