import OrbitWindow
/-! Exact finite certificates for closed invariant systems with finitely many orbits. -/
open Set Topology
namespace OrbitPeel

def classes (X : Space) : Set Space := orb '' X

def omitWord (X : Space) (w : Word) : Space :=
  {x | x ∈ X ∧ ∀ t, shift t x ∉ cyl w}

def peel (X : Space) : List Word → Space
  | [] => X
  | w :: l => peel (omitWord X w) l

def Valid (X : Space) : List Word → Prop
  | [] => X = ∅
  | w :: l => (cyl w ∩ X).Subsingleton ∧ Valid (omitWord X w) l

theorem peel_iff {x : Tape} {X : Space} {l : List Word} :
    x ∈ peel X l ↔ x ∈ X ∧ ∀ w ∈ l, ∀ t, shift t x ∉ cyl w := by
  induction l generalizing X with
  | nil => simp [peel]
  | cons w l ih =>
    rw [peel, ih]
    simp [omitWord, and_assoc]

theorem omit_closed {X : Space} (hc : IsClosed X) (w : Word) :
    IsClosed (omitWord X w) := by
  have he : omitWord X w = X ∩ ⋂ t : ℤ, shift t ⁻¹' (cyl w)ᶜ := by
    ext x
    simp [omitWord]
  rw [he]
  exact hc.inter (isClosed_iInter fun t =>
    (cyl_clopen w).2.isClosed_compl.preimage (shift_cont t))

theorem omit_inv {X : Space} (hi : Inv X) (w : Word) : Inv (omitWord X w) := by
  intro x hx t
  refine ⟨hi hx.1 t, fun s hs => hx.2 (s+t) ?_⟩
  rwa [shift_add] at hs

theorem countable_classes {X : Space} (h : (classes X).Countable) : X.Countable := by
  have hc : (⋃₀ classes X).Countable := by
    apply h.sUnion
    rintro _ ⟨x,_,rfl⟩
    exact countable_range _
  apply hc.mono
  intro x hx
  have hs : orb x ∈ classes X := ⟨x,hx,rfl⟩
  exact Set.mem_sUnion.mpr ⟨orb x, hs, self_orb x⟩

theorem recovered {X : Space} {w : Word} {x : Tape} (hi : Inv X)
    (hs : (cyl w ∩ X).Subsingleton) (hx : x ∈ cyl w ∩ X) :
    classes X = insert (orb x) (classes (omitWord X w)) := by
  ext A
  constructor
  · rintro ⟨y,hy,rfl⟩
    by_cases ho : ∀ t, shift t y ∉ cyl w
    · exact Or.inr ⟨y,⟨hy,ho⟩,rfl⟩
    push_neg at ho
    obtain ⟨t,ht⟩ := ho
    have he : shift t y = x := hs ⟨ht,hi hy t⟩ hx
    exact Or.inl (orb_eq (x := x) (y := y) ⟨t,he⟩).symm
  · rintro (rfl|⟨y,hy,rfl⟩)
    · exact ⟨x,hx.2,rfl⟩
    · exact ⟨y,hy.1,rfl⟩

theorem omit_sub {X : Space} (w : Word) : classes (omitWord X w) ⊆ classes X := by
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨y,hy.1,rfl⟩

theorem deleted {X : Space} {w : Word} {x : Tape} (hx : x ∈ cyl w) :
    orb x ∉ classes (omitWord X w) := by
  rintro ⟨y,hy,he⟩
  have hh : x ∈ orb y := he.symm ▸ self_orb x
  obtain ⟨t,ht⟩ := hh
  exact hy.2 t (by change shift t y = x at ht; rwa [ht])

theorem valid_finite {X : Space} (hi : Inv X) {l : List Word} (h : Valid X l) :
    (classes X).Finite := by
  induction l generalizing X with
  | nil =>
    have he : X = ∅ := h
    simp [he, classes]
  | cons w l ih =>
    rw [Valid] at h
    have hf := ih (omit_inv hi w) h.2
    by_cases hn : (cyl w ∩ X).Nonempty
    · obtain ⟨x,hx⟩ := hn
      rw [recovered hi h.1 hx]
      exact hf.insert _
    · apply hf.subset
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,⟨hx,fun t ht => hn ⟨_,ht,hi hx t⟩⟩,rfl⟩

theorem short_list (F : Finset Space) (X : Space) (hc : IsClosed X) (hi : Inv X)
    (bound : classes X ⊆ ↑F) : ∃ l, Valid X l ∧ l.length ≤ F.card := by
  classical
  induction F using Finset.strongInductionOn generalizing X with
  | _ F ih =>
    by_cases h : X = ∅
    · exact ⟨[],h,Nat.zero_le _⟩
    have hf : (classes X).Finite := F.finite_toSet.subset bound
    obtain ⟨x,hx,w,hw,hs⟩ := isolate hc (countable_classes hf.countable)
      (Set.nonempty_iff_ne_empty.mpr h)
    have hmem : orb x ∈ F := bound ⟨x,hx,rfl⟩
    have bs : classes (omitWord X w) ⊆ ↑(F.erase (orb x)) := by
      intro y hy
      refine Finset.mem_erase.mpr ⟨?_,bound (omit_sub w hy)⟩
      rintro rfl
      exact deleted hw hy
    obtain ⟨l,hl,le⟩ := ih _ (Finset.erase_ssubset hmem) _ (omit_closed hc w)
      (omit_inv hi w) bs
    refine ⟨w::l,⟨hs,hl⟩,?_⟩
    rw [List.length_cons]
    exact Nat.succ_le_of_lt (lt_of_le_of_lt le (Finset.card_erase_lt_of_mem hmem))

theorem list_iff_finite {X : Space} (hc : IsClosed X) (hi : Inv X) :
    (∃ l, Valid X l) ↔ (classes X).Finite := by
  constructor
  · rintro ⟨l,hl⟩
    exact valid_finite hi hl
  · intro hf
    obtain ⟨l,hl,_⟩ := short_list hf.toFinset X hc hi (by simp)
    exact ⟨l,hl⟩
end OrbitPeel

#print axioms OrbitPeel.peel_iff
#print axioms OrbitPeel.omit_closed
#print axioms OrbitPeel.omit_inv
#print axioms OrbitPeel.countable_classes
#print axioms OrbitPeel.recovered
#print axioms OrbitPeel.omit_sub
#print axioms OrbitPeel.deleted
#print axioms OrbitPeel.valid_finite
#print axioms OrbitPeel.short_list
#print axioms OrbitPeel.list_iff_finite
