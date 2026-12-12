import OrbitTail
import OrbitCount
/-! Each infinite orbit admits at most one periodic asymptote on each side. -/
open Set
namespace OrbitPeel

theorem tail_symm {d : Bool} {x y : Tape} (h : Tail d x y) : Tail d y x := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,fun i hi => (hk i hi).symm⟩

theorem tail_trans {d : Bool} {x y z : Tape} (h : Tail d x y) (g : Tail d y z) :
    Tail d x z := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := g
  exact ⟨max k l,fun i hi => (hk i (by omega)).trans (hl i (by omega))⟩

theorem tail_shift {d : Bool} {x y : Tape} (h : Tail d x y) (t : ℤ) :
    Tail d (shift t x) (shift t y) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k - dir d t,?_⟩
  intro i hi
  have he := hk (i+dir d t) (by omega)
  rwa [dir_add,dir_dir] at he

theorem uniform_ray (d : Bool) {F : Set (Tape × Tape)} (hf : F.Finite) :
    ∃ N : ℤ, ∀ p ∈ F, (∀ i : ℤ, -N ≤ i → p.1 (dir d i) = p.2 (dir d i)) → p.1 = p.2 := by
  induction F,hf using Set.Finite.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert z S _ _ ih =>
    obtain ⟨N,hN⟩ := ih
    have hz : ∃ j : ℤ, z.1 (dir d j) = z.2 (dir d j) → z.1 = z.2 := by
      by_cases he : z.1 = z.2
      · exact ⟨0,fun _ => he⟩
      obtain ⟨i,hi⟩ := Function.ne_iff.mp he
      exact ⟨dir d i,fun he' => (hi (by simpa using he')).elim⟩
    obtain ⟨j,hj⟩ := hz
    refine ⟨max N (-j),?_⟩
    rintro p (rfl|hp) hu
    · exact hj (hu j (by omega))
    · exact hN p hp (fun i hi => hu i (by omega))

theorem periodic_unique {x y : Tape} {d : Bool} (hx : (orb x).Finite)
    (hy : (orb y).Finite) (h : Tail d x y) : x = y := by
  obtain ⟨N,hN⟩ := uniform_ray d (hx.prod hy)
  obtain ⟨k,hk⟩ := h
  let t := dir d (k+N)
  have he : shift t x = shift t y := by
    apply hN (shift t x,shift t y) ⟨⟨t,rfl⟩,⟨t,rfl⟩⟩
    intro i hi
    have hai := hk (i+(k+N)) (by omega)
    rwa [dir_add] at hai
  simpa using congrArg (shift (-t)) he

def ends (d : Bool) (A : Space) : Set Space :=
  {B | B.Finite ∧ ∃ u v, B = orb u ∧ A = orb v ∧ Tail d u v}

theorem ends_subsingleton (d : Bool) (A : Space) : (ends d A).Subsingleton := by
  rintro B ⟨hb,u,v,rfl,rfl,h⟩ C ⟨hc,w,z,rfl,he,g⟩
  have hz : z ∈ orb v := he.symm ▸ self_orb z
  obtain ⟨t,ht⟩ := hz
  change shift t v = z at ht
  subst z
  have heq : orb (shift t u) = orb u := orb_eq ⟨t,rfl⟩
  have he' := periodic_unique (show (orb (shift t u)).Finite by rwa [heq]) hc
    (tail_trans (tail_shift h t) (tail_symm g))
  rw [← heq,he']

theorem finite_derivative_classes {X : Space} (hc : IsClosed X) (hi : Inv X)
    (h : (longOrbits X).Finite) : (classes (D X)).Finite := by
  let E := fun A => ends false A ∪ ends true A
  have he : (⋃ A ∈ longOrbits X, E A).Finite := h.biUnion (fun A _ =>
    (ends_subsingleton false A).finite.union (ends_subsingleton true A).finite)
  apply (h.union he).subset
  rintro _ ⟨x,hx,rfl⟩
  by_cases hf : (orb x).Finite
  · obtain ⟨d,u,hu,v,hv,hn,ht⟩ := boundary hc hi hx hf
    have hu' := orb_eq hu
    have hv' : (orb v).Infinite := fun hh =>
      hn (periodic_unique (by rwa [hu']) hh ht)
    have ha : orb v ∈ longOrbits X := ⟨⟨v,hv,rfl⟩,hv'⟩
    have hmv : orb x ∈ ends d (orb v) := ⟨hf,u,v,hu'.symm,rfl,ht⟩
    apply Or.inr
    apply Set.mem_biUnion ha
    cases d
    · exact Or.inl hmv
    · exact Or.inr hmv
  · exact Or.inl ⟨⟨x,D_sub hc hx,rfl⟩,hf⟩

end OrbitPeel

#print axioms OrbitPeel.tail_symm
#print axioms OrbitPeel.tail_trans
#print axioms OrbitPeel.tail_shift
#print axioms OrbitPeel.uniform_ray
#print axioms OrbitPeel.periodic_unique
#print axioms OrbitPeel.ends_subsingleton
#print axioms OrbitPeel.finite_derivative_classes
