import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Instances.Int
import Mathlib.Data.Finset.Card

/-! Finite partial binary words on the integer line. -/
open Set Topology Filter
namespace OrbitPeel
abbrev Tape := ℤ → Bool
abbrev Word := Finset (ℤ × Bool)
abbrev Space := Set Tape

def shift (t : ℤ) (x : Tape) : Tape := fun i => x (i+t)

def orb (x : Tape) : Space := range (fun t : ℤ => shift t x)

def Inv (X : Space) : Prop := ∀ ⦃x⦄, x ∈ X → ∀ t, shift t x ∈ X

def cyl (w : Word) : Space := {x | ∀ p ∈ w, x p.1 = p.2}

def agrees (F : Finset ℤ) (x : Tape) : Word := F.image fun t => (t, x t)

@[simp] theorem shift_zero (x : Tape) : shift 0 x = x := by
  funext i
  simp [shift]

@[simp] theorem shift_add (m n : ℤ) (x : Tape) :
    shift m (shift n x) = shift (m+n) x := by
  funext i
  simp [shift, add_assoc]

theorem shift_cont (t : ℤ) : Continuous (shift t) := by
  exact continuous_pi fun i => continuous_apply (i+t)

theorem self_orb (x : Tape) : x ∈ orb x := ⟨0, shift_zero x⟩

theorem orb_trans {x y z : Tape} (h : x ∈ orb y) (g : y ∈ orb z) : x ∈ orb z := by
  obtain ⟨m,rfl⟩ := h
  obtain ⟨n,rfl⟩ := g
  exact ⟨m+n,(shift_add m n z).symm⟩

theorem orb_symm {x y : Tape} (h : x ∈ orb y) : y ∈ orb x := by
  obtain ⟨m,rfl⟩ := h
  exact ⟨-m, by simp⟩

theorem orb_eq {x y : Tape} (h : x ∈ orb y) : orb x = orb y :=
  Set.Subset.antisymm (fun _ hx => orb_trans hx h) (fun _ hy => orb_trans hy (orb_symm h))

theorem orb_sub {X : Space} (hi : Inv X) {x : Tape} (hx : x ∈ X) : orb x ⊆ X := by
  rintro _ ⟨n,rfl⟩
  exact hi hx n

theorem agrees_iff {F : Finset ℤ} {x y : Tape} :
    y ∈ cyl (agrees F x) ↔ ∀ i ∈ F, y i = x i := by
  simp [cyl, agrees]

theorem cyl_clopen (w : Word) : IsClopen (cyl w) := by
  have e : cyl w = ⋂ p : ↥w, {x : Tape | x p.val.1 = p.val.2} := by
    ext x
    simp [cyl]
  rw [e]
  constructor
  · exact isClosed_iInter fun p =>
      isClosed_eq (continuous_apply p.val.1) continuous_const
  · apply isOpen_iInter_of_finite
    intro p
    have hh : Continuous (fun x : Tape => x p.val.1) := continuous_apply _
    exact (isOpen_discrete ({p.val.2} : Set Bool)).preimage hh

theorem cyl_basis {U : Space} {x : Tape} (h : U ∈ 𝓝 x) :
    ∃ w, x ∈ cyl w ∧ cyl w ⊆ U := by
  obtain ⟨s, hsu, hs, hx⟩ := mem_nhds_iff.mp h
  obtain ⟨F, v, hv, hf⟩ := isOpen_pi_iff.mp hs x hx
  refine ⟨agrees F x, agrees_iff.mpr (fun _ _ => rfl), ?_⟩
  intro y hy
  apply hsu
  apply hf
  intro i hi
  rw [agrees_iff.mp hy i hi]
  exact (hv i hi).2

theorem isolate {X : Space} (hc : IsClosed X) (h : X.Countable) (hne : X.Nonempty) :
    ∃ x ∈ X, ∃ w, x ∈ cyl w ∧ (cyl w ∩ X).Subsingleton := by
  classical
  letI := TopologicalSpace.upgradeIsCompletelyMetrizable Tape
  by_contra he
  have hp : Perfect X := by
    refine ⟨hc, preperfect_iff_nhds.mpr ?_⟩
    intro x hx U hu
    obtain ⟨w,hw,sub⟩ := cyl_basis hu
    by_contra hh
    have huq : ∀ y ∈ cyl w ∩ X, y = x :=
      fun y hy => Classical.byContradiction fun hn => hh ⟨y, ⟨sub hy.1,hy.2⟩,hn⟩
    exact he ⟨x,hx,w,hw,fun a ha b hb => (huq a ha).trans (huq b hb).symm⟩
  obtain ⟨f,hf,_,hinj⟩ := hp.exists_nat_bool_injection hne
  have hh : (Set.range f).Countable := h.mono hf

  have e : (univ : Set (ℕ → Bool)) = f ⁻¹' range f := by ext x; simp
  have hc' : Countable (ℕ → Bool) :=
    Set.countable_univ_iff.mp (e.symm ▸ (hh.preimage hinj : (f ⁻¹' range f).Countable))
  obtain ⟨g,hg⟩ := Countable.exists_injective_nat (ℕ → Bool)
  let b : Set ℕ → (ℕ → Bool) := fun A i => decide (i ∈ A)
  have hb : Function.Injective b := by
    intro A B hAB
    ext i
    have eq := congrFun hAB i
    simpa [b] using eq
  exact Function.cantor_injective (g ∘ b) (hg.comp hb)
end OrbitPeel

#print axioms OrbitPeel.shift_zero
#print axioms OrbitPeel.shift_add
#print axioms OrbitPeel.shift_cont
#print axioms OrbitPeel.self_orb
#print axioms OrbitPeel.orb_trans
#print axioms OrbitPeel.orb_symm
#print axioms OrbitPeel.orb_eq
#print axioms OrbitPeel.orb_sub
#print axioms OrbitPeel.agrees_iff
#print axioms OrbitPeel.cyl_clopen
#print axioms OrbitPeel.cyl_basis
#print axioms OrbitPeel.isolate
