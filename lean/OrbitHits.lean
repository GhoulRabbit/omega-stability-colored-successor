import OrbitDerivative
import OrbitPeel
/-! The same two quantifiers suffice after any finite list of orbit deletions. -/
open Set Topology
namespace OrbitPeel

def allowed (l : List Word) (t : ℤ) : Space :=
  {x | ∀ a ∈ l, shift t x ∉ cyl a}

def cut (w : Word) (l : List Word) (I : Finset ℤ) : Space :=
  cyl w ∩ ⋂ t ∈ I, allowed l t

theorem allowed_clopen (l : List Word) (t : ℤ) : IsClopen (allowed l t) := by
  have he : allowed l t = ⋂ a : ↥l.toFinset, shift t ⁻¹' (cyl a.val)ᶜ := by
    ext x
    simp [allowed]
  rw [he]
  exact ⟨isClosed_iInter (fun a => (cyl_clopen a.val).2.isClosed_compl.preimage (shift_cont t)),
    isOpen_iInter_of_finite (fun a => (cyl_clopen a.val).1.isOpen_compl.preimage (shift_cont t))⟩

theorem cut_clopen (w : Word) (l : List Word) (I : Finset ℤ) :
    IsClopen (cut w l I) := by
  have he : (⋂ t ∈ I, allowed l t) = ⋂ t : ↥I, allowed l t.val := by
    ext x
    simp
  rw [cut,he]
  exact (cyl_clopen w).inter
    ⟨isClosed_iInter (fun a => (allowed_clopen _ _).1),
    isOpen_iInter_of_finite (fun a => (allowed_clopen _ _).2)⟩

def Hit (X : Space) (l : List Word) (w : Word) : Prop :=
  ∀ I, (cut w l I ∩ X).Infinite

theorem hit_iff {X : Space} (hc : IsClosed X) {l : List Word} {w : Word} :
    Hit X l w ↔ (cyl w ∩ peel (D X) l).Nonempty := by
  have eh : ∀ I, (cut w l I ∩ X).Infinite ↔ (cut w l I ∩ D X).Nonempty :=
    fun I => infinite_hit ((cut_clopen w l I).1.inter hc).isCompact (cut_clopen w l I).2
  constructor
  · intro h
    have hs := ((cyl_clopen w).1.inter (closed_D X)).isCompact
    have hh : ∀ I : Finset ℤ, ((cyl w ∩ D X) ∩ ⋂ t ∈ I, allowed l t).Nonempty := by
      intro I
      obtain ⟨x,⟨hw,ha⟩,hd⟩ := (eh I).mp (h I)
      exact ⟨x,⟨hw,hd⟩,ha⟩
    obtain ⟨x,⟨hw,hd⟩,ha⟩ := hs.inter_iInter_nonempty _ (fun t => (allowed_clopen l t).1) hh
    refine ⟨x,hw,peel_iff.mpr ⟨hd,?_⟩⟩
    intro a hl t
    exact (mem_iInter.mp ha t : x ∈ allowed l t) a hl
  · rintro ⟨x,hw,ha⟩ I
    obtain ⟨hd,hf⟩ := peel_iff.mp ha
    apply (eh I).mpr
    refine ⟨x,⟨hw,?_⟩,hd⟩
    exact mem_iInter₂.mpr fun t _ a hl => hf a hl t

theorem add_bit {x : Tape} {i : ℤ} {b : Bool} {w : Word} :
    x ∈ cyl (insert (i,b) w) ↔ x i = b ∧ x ∈ cyl w := by
  simp [cyl]

def UniqueWord (X : Space) (l : List Word) (w : Word) : Prop :=
  ∀ i, ¬ (Hit X l (insert (i,false) w) ∧ Hit X l (insert (i,true) w))

theorem unique_iff {X : Space} (hc : IsClosed X) {l : List Word} {w : Word} :
    UniqueWord X l w ↔ (cyl w ∩ peel (D X) l).Subsingleton := by
  constructor
  · intro h x hx y hy
    have hit : ∀ z ∈ cyl w ∩ peel (D X) l, ∀ i, Hit X l (insert (i,z i) w) :=
      fun z hz i => (hit_iff hc).mpr ⟨z,add_bit.mpr ⟨rfl,hz.1⟩,hz.2⟩
    funext i
    have hu := hit x hx i
    have hv := hit y hy i
    cases hx' : x i <;> cases hy' : y i
    · rfl
    · rw [hx'] at hu
      rw [hy'] at hv
      exact (h i ⟨hu,hv⟩).elim
    · rw [hx'] at hu
      rw [hy'] at hv
      exact (h i ⟨hv,hu⟩).elim
    · rfl
  · rintro h i ⟨ha,hb⟩
    obtain ⟨x,hx,fx⟩ := (hit_iff hc).mp ha
    obtain ⟨y,hy,fy⟩ := (hit_iff hc).mp hb
    obtain ⟨a,c⟩ := add_bit.mp hx
    obtain ⟨b,d⟩ := add_bit.mp hy
    have he := h ⟨c,fx⟩ ⟨d,fy⟩
    subst y
    simp [a] at b

def Check (X : Space) (done : List Word) : List Word → Prop
  | [] => ¬ Hit X done ∅
  | w :: l => UniqueWord X done w ∧ Check X (w::done) l

theorem cons_done (Y : Space) (done : List Word) (w : Word) :
    peel Y (w::done) = omitWord (peel Y done) w := by
  ext x
  rw [peel_iff]
  change _ ↔ x ∈ peel Y done ∧ ∀ t, shift t x ∉ cyl w
  rw [peel_iff]
  simp [and_assoc,and_left_comm,and_comm]

theorem check_iff {X : Space} (hc : IsClosed X) (done l : List Word) :
    Check X done l ↔ Valid (peel (D X) done) l := by
  induction l generalizing done with
  | nil =>
    rw [Check,Valid,hit_iff hc]
    have he : cyl ∅ = univ := by ext; simp [cyl]
    simp [he,Set.nonempty_iff_ne_empty]
  | cons w l ih => rw [Check,Valid,unique_iff hc,ih,cons_done]

theorem finite_D_iff {X : Space} (hc : IsClosed X) (hi : Inv X) :
    (classes (D X)).Finite ↔ ∃ l, Check X [] l := by
  rw [← list_iff_finite (closed_D X) (D_inv hi)]
  exact exists_congr (fun l => (check_iff hc [] l).symm)

theorem sound {X : Space} (hc : IsClosed X) (hi : Inv X)
    {l : List Word} (hl : Check X [] l) : X.Countable :=
  countable_of_D (countable_classes ((finite_D_iff hc hi).mpr ⟨l,hl⟩).countable)

end OrbitPeel

#print axioms OrbitPeel.allowed_clopen
#print axioms OrbitPeel.cut_clopen
#print axioms OrbitPeel.hit_iff
#print axioms OrbitPeel.add_bit
#print axioms OrbitPeel.unique_iff
#print axioms OrbitPeel.cons_done
#print axioms OrbitPeel.check_iff
#print axioms OrbitPeel.finite_D_iff
#print axioms OrbitPeel.sound
