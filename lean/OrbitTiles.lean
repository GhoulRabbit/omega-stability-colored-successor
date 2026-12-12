import OrbitMarks
import OrbitDiagram
/-! Realized edges between levels and the refinement of offsets. -/
open Set
namespace OrbitPeel

theorem trace_tag {X : Space} (hi : Inv X) {n : ℕ} {x y : Tape}
    (hx : x ∈ X) (hy : y ∈ X) {a b : ℤ} (he : tag n x a = tag n y b)
    {d : ℕ} (hs : Span X n x a d) :
    tag n x (a+d) = tag n y (b+d) := by
  induction d with
  | zero => simpa using he
  | succ d ih =>
    have h := tag_iff.mp (ih (span_mono hs (by omega)))
    have he' : view n x (a+(d.succ:ℤ)) = view n y (b+(d.succ:ℤ)) := by
      simpa only [Nat.cast_succ, add_assoc] using (view_le (m:=n) h (by omega))
    exact tag_of_next he' (next_letter hi hx hy he' (hs.2 d.succ (by omega) le_rfl))

theorem trace_span {X : Space} (hi : Inv X) {n : ℕ} {x y : Tape}
    (hx : x ∈ X) (hy : y ∈ X) {a b : ℤ} (he : tag n x a = tag n y b)
    {d : ℕ} (hs : Span X n x a d) : Span X n y b d := by
  constructor
  · rw [mark,← see he]
    exact hs.1
  intro k hk hb h
  apply hs.2 k hk hb
  rw [mark,see (trace_tag hi hx hy he (span_mono hs hb))]
  exact h

def Cell (X : Space) (n v i : ℕ) : Space :=
  {x | x ∈ X ∧ Span X n x (-(i:ℤ)) i ∧ tag n x (-(i:ℤ)) = v}

def Edge (X : Space) (n m u : ℕ) (q : Node) : Prop :=
  ∃ x ∈ X, Span X m x 0 q.2 ∧ tag m x 0 = q.1 ∧
    mark X n x q.2 ∧ tag n x q.2 = u

def towers (X : Space) (N : ℕ → ℕ) : Diagram where
  root p := (Cell X (N 0) p.1 p.2).Nonempty
  step i := Edge X (N i) (N (i+1))

theorem closed_cell {X : Space} (hc : IsClosed X) (n v d : ℕ) :
    IsClosed (Cell X n v d) :=
  hc.inter ((span_closed X n _ d).inter (tag_closed n _ v))

theorem cell_iff {X : Space} (hi : Inv X) {n v d : ℕ} :
    (Cell X n v d).Nonempty ↔ ∃ x ∈ X, Span X n x 0 d ∧ tag n x 0 = v := by
  constructor
  · rintro ⟨x,hx,hs,he⟩
    refine ⟨_,hi hx (-(d:ℤ)),?_,?_⟩
    · simpa only [span_shift,zero_add] using hs
    · rwa [tag_shift,zero_add]
  · rintro ⟨x,hx,hs,he⟩
    refine ⟨_,hi hx d,?_,?_⟩
    · simpa only [span_shift,neg_add_cancel] using hs
    · rwa [tag_shift,neg_add_cancel]

theorem extend_cell {X : Space} (hi : Inv X) {n m u j : ℕ} {q : Node}
    (h : Edge X n m u q) (hle : n ≤ m) (hn : (Cell X n u j).Nonempty) :
    (Cell X m q.1 (q.2+j)).Nonempty := by
  obtain ⟨x,hx,hs,ht,_,hv⟩ := h
  obtain ⟨y,hy,hy',hy''⟩ := (cell_iff hi).mp hn
  have hlow := trace_span hi hy hx (hy''.trans hv.symm) hy'
  apply (cell_iff hi).mpr
  refine ⟨x,hx,⟨hs.1,?_⟩,ht⟩
  intro i hi' hle' hm
  by_cases hh : i ≤ q.2
  · exact hs.2 i hi' hh hm
  · apply hlow.2 (i-q.2) (by omega) (by omega)
    rw [show (q.2:ℤ) + ↑(i-q.2) = 0 + (i:ℤ) by omega]
    exact mark_le hm hle

theorem refine_cell {X : Space} (hi : Inv X) {n m u j : ℕ} {q : Node}
    (h : Edge X n m u q) (hle : n ≤ m) (hn : (Cell X n u j).Nonempty) :
    Cell X m q.1 (q.2+j) ⊆ Cell X n u j := by
  obtain ⟨x,hx,hs,ht,_,hv⟩ := h
  obtain ⟨y,hy,hy',hy''⟩ := (cell_iff hi).mp hn
  rintro z ⟨hz,_,hh⟩
  have he := tag_le (trace_tag hi hx hz (ht.trans hh.symm) hs) hle
  rw [zero_add, show -(↑(q.2+j) : ℤ) + ↑q.2 = -(j:ℤ) by omega,hv] at he
  exact ⟨hz,trace_span hi hy hz (hy''.trans he) hy',he.symm⟩

theorem cell_past {X : Space} (hi : Inv X) {n u d : ℕ} {x y : Tape}
    (hx : x ∈ Cell X n u d) (hy : y ∈ Cell X n u d) :
    view n x 0 = view n y 0 := by
  have he := trace_tag hi hx.1 hy.1 (hx.2.2.trans hy.2.2.symm) hx.2.1
  rw [neg_add_cancel] at he
  exact see he

end OrbitPeel

#print axioms OrbitPeel.trace_tag
#print axioms OrbitPeel.trace_span
#print axioms OrbitPeel.closed_cell
#print axioms OrbitPeel.cell_iff
#print axioms OrbitPeel.extend_cell
#print axioms OrbitPeel.refine_cell
#print axioms OrbitPeel.cell_past
