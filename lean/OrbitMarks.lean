import OrbitWindow
/-! Special words and the forced part between consecutive marked sites.
Here level n records n+1 letters, in reverse chronological order. -/
open Set
namespace OrbitPeel

def view (n : ℕ) (x : Tape) (a : ℤ) : Fin (n+1) → Bool :=
  fun i => x (a-i.val)

noncomputable def number (n : ℕ) : (Fin (n+1) → Bool) → ℕ :=
  Classical.choose (Countable.exists_injective_nat (Fin (n+1) → Bool))

noncomputable def tag (n : ℕ) (x : Tape) (a : ℤ) : ℕ :=
  number (n+1) (view (n+1) x (a+1))

def special (X : Space) (n : ℕ) (w : Fin (n+1) → Bool) : Prop :=
  ∃ y ∈ X, ∃ z ∈ X, view n y 0 = w ∧ view n z 0 = w ∧ y 1 ≠ z 1

def mark (X : Space) (n : ℕ) (x : Tape) (a : ℤ) : Prop := special X n (view n x a)

def Span (X : Space) (n : ℕ) (x : Tape) (a : ℤ) (d : ℕ) : Prop :=
  mark X n x a ∧ ∀ i : ℕ, 0 < i → i ≤ d → ¬ mark X n x (a+i)

theorem span_mono {X : Space} {n d k : ℕ} {x : Tape} {a : ℤ}
    (h : Span X n x a d) (hl : k ≤ d) : Span X n x a k :=
  ⟨h.1, fun i hi hb => h.2 i hi (le_trans hb hl)⟩

theorem view_cont (n : ℕ) (a : ℤ) : Continuous (fun x => view n x a) :=
  continuous_pi fun i => continuous_apply (a-i.val)

theorem mark_clopen (X : Space) (n : ℕ) (a : ℤ) :
    IsClopen {x | mark X n x a} := by
  let U := {w | special X n w}
  exact ⟨(isClosed_discrete U).preimage (view_cont n a),
         (isOpen_discrete U).preimage (view_cont n a)⟩

theorem span_closed (X : Space) (n : ℕ) (a : ℤ) (d : ℕ) :
    IsClosed {x | Span X n x a d} := by
  have e : {x | Span X n x a d} = {x | mark X n x a} ∩
      ⋂ i : ℕ, ⋂ (_ : 0 < i), ⋂ (_ : i ≤ d), {x | mark X n x (a+i)}ᶜ := by
    ext
    simp [Span]
  rw [e]
  exact (mark_clopen X n a).1.inter (isClosed_iInter fun i => isClosed_iInter
    fun _ => isClosed_iInter fun _ => (mark_clopen X n (a+i)).2.isClosed_compl)

theorem tag_closed (n : ℕ) (a : ℤ) (b : ℕ) : IsClosed {x | tag n x a = b} := by
  let U := {w | number (n+1) w = b}
  exact (isClosed_discrete U).preimage (view_cont (n+1) (a+1))

theorem tag_iff {n : ℕ} {x y : Tape} {a b : ℤ} :
    tag n x a = tag n y b ↔ view (n+1) x (a+1) = view (n+1) y (b+1) := by
  have h : Function.Injective (number (n+1)) :=
    Classical.choose_spec (Countable.exists_injective_nat _)
  exact h.eq_iff

theorem view_iff {n : ℕ} {x y : Tape} {a b : ℤ} :
    view n x a = view n y b ↔ ∀ i : ℕ, i ≤ n → x (a-i) = y (b-i) := by
  constructor
  · exact fun h i hi => congrFun h ⟨i,by omega⟩
  · exact fun h => funext fun i => h i.val (by omega)

theorem view_le {m n : ℕ} {x y : Tape} {a b : ℤ} (h : view n x a = view n y b)
    (hl : m ≤ n) : view m x a = view m y b :=
  view_iff.mpr fun i hi => view_iff.mp h i (le_trans hi hl)

theorem tag_le {m n : ℕ} {x y : Tape} {a b : ℤ} (h : tag n x a = tag n y b)
    (hl : m ≤ n) : tag m x a = tag m y b :=
  tag_iff.mpr (view_le (tag_iff.mp h) (by omega))

theorem see {n : ℕ} {x y : Tape} {a b : ℤ} (h : tag n x a = tag n y b) :
    view n x a = view n y b := by
  apply view_iff.mpr
  intro i hi
  have he := view_iff.mp (tag_iff.mp h) (i+1) (by omega)
  simpa using he

theorem mark_le {X : Space} {n m : ℕ} {x : Tape} {a : ℤ} (h : mark X n x a)
    (hl : m ≤ n) : mark X m x a := by
  obtain ⟨y,hy,z,hz,h1,h2,h3⟩ := h
  exact ⟨y,hy,z,hz,view_le h1 hl,view_le h2 hl,h3⟩

theorem view_shift (n : ℕ) (x : Tape) (a t : ℤ) :
    view n (shift t x) a = view n x (a+t) := by
  funext i
  simp only [view,shift]
  congr 1
  omega

theorem tag_shift (n : ℕ) (x : Tape) (a t : ℤ) :
    tag n (shift t x) a = tag n x (a+t) := by
  rw [tag_iff,view_shift, show a+1+t=a+t+1 by omega]

theorem mark_shift {X : Space} {n : ℕ} {x : Tape} {a t : ℤ} :
    mark X n (shift t x) a ↔ mark X n x (a+t) := by
  simp only [mark,view_shift]

theorem span_shift {X : Space} {n d : ℕ} {x : Tape} {a t : ℤ} :
    Span X n (shift t x) a d ↔ Span X n x (a+t) d := by
  simp only [Span,mark_shift,add_right_comm a _ t]

theorem next_letter {X : Space} (hi : Inv X) {n : ℕ} {x y : Tape}
    (hx : x ∈ X) (hy : y ∈ X) {a b : ℤ} (he : view n x a = view n y b)
    (hn : ¬mark X n x a) : x (a+1) = y (b+1) := by
  by_contra h
  apply hn
  refine ⟨_,hi hx a,_,hi hy b,?_,?_,?_⟩
  · rw [view_shift,zero_add]
  · rw [view_shift,zero_add,he]
  · simpa [shift,add_comm] using h

theorem tag_of_next {n : ℕ} {x y : Tape} {a b : ℤ}
    (he : view n x a = view n y b) (hn : x (a+1) = y (b+1)) :
    tag n x a = tag n y b := by
  apply tag_iff.mpr
  apply view_iff.mpr
  rintro (_|i) hi
  · simpa using hn
  · simpa using (view_iff.mp he i (by omega))

end OrbitPeel

#print axioms OrbitPeel.span_mono
#print axioms OrbitPeel.view_cont
#print axioms OrbitPeel.mark_clopen
#print axioms OrbitPeel.span_closed
#print axioms OrbitPeel.tag_closed
#print axioms OrbitPeel.tag_iff
#print axioms OrbitPeel.view_iff
#print axioms OrbitPeel.view_le
#print axioms OrbitPeel.tag_le
#print axioms OrbitPeel.see
#print axioms OrbitPeel.mark_le
#print axioms OrbitPeel.view_shift
#print axioms OrbitPeel.tag_shift
#print axioms OrbitPeel.mark_shift
#print axioms OrbitPeel.span_shift
#print axioms OrbitPeel.next_letter
#print axioms OrbitPeel.tag_of_next
