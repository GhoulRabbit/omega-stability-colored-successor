import OrbitMissing
/-! Coding all pasts with marks, leaving a countable exception. -/
open Set
namespace OrbitPeel

theorem encode_past {X : Space} (hi : Inv X) {N : ℕ → ℕ} (hm : Monotone N)
    {x : Tape} (hx : x ∈ X) (h : ∀ k, ∃ i : ℕ, mark X (N k) x (-(i:ℤ))) :
    ∃ p ∈ paths (towers X N), sees X N p x := by
  choose d hd using fun k => closest (h k)
  have inc (k : ℕ) : d k ≤ d (k+1) :=
    nearer (hd k) (mark_le (hd (k+1)).1 (hm (Nat.le_succ k)))
  let p : Route := fun k => (tag (N k) x (-(d k:ℤ)),d k - (if k = 0 then 0 else d (k-1)))
  have first (k : ℕ) : (p k).1 = tag (N k) x (-(d k:ℤ)) := rfl
  have step (k : ℕ) : (p (k+1)).2 = d (k+1)-d k := by simp [p]
  have off (k : ℕ) : offset p k = d k := by
    induction k with
    | zero => simp [offset,p]
    | succ k ih =>
      rw [offset,step,ih]
      exact Nat.sub_add_cancel (inc k)
  have hs : sees X N p x := by
    intro k
    rw [room,off]
    exact ⟨hx,hd k,rfl⟩
  refine ⟨p,⟨⟨x,hs 0⟩,?_⟩,hs⟩
  intro k
  refine ⟨shift (-(d (k+1):ℤ)) x,hi hx _,?_,?_,?_,?_⟩
  · rw [span_shift,zero_add,step]
    exact span_mono (hd (k+1)) (Nat.sub_le _ _)
  · rw [tag_shift,zero_add,first]
  · have hle := inc k
    rw [mark_shift,step,show (↑(d (k+1)-d k):ℤ)+ -↑(d (k+1)) = -↑(d k) by omega]
    exact (hd k).1
  · have hle := inc k
    rw [tag_shift,step,show (↑(d (k+1)-d k):ℤ)+ -↑(d (k+1)) = -↑(d k) by omega,first]

theorem count_pasts {X : Space} (hi : Inv X) {N : ℕ → ℕ} (hs : StrictMono N)
    (hp : (paths (towers X N)).Countable) : (past '' X).Countable := by
  let f : Route → Set (ℕ → Bool) := fun p => past '' {x | sees X N p x}
  have hf : ∀ p, (f p).Subsingleton := by
    rintro p _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact same_past hi hs hx hy
  have h₁ : (⋃ p ∈ paths (towers X N), f p).Countable := hp.biUnion fun p _ => (hf p).countable
  have h₂ : (⋃ k, past '' blank X (N k)).Countable :=
    countable_iUnion fun k => (blank_finite hi (N k)).countable
  apply (h₁.union h₂).mono
  rintro _ ⟨x,hx,rfl⟩
  by_cases h : ∀ k, ∃ i : ℕ, mark X (N k) x (-(i:ℤ))
  · obtain ⟨p,hp',hs'⟩ := encode_past hi hs.monotone hx h
    exact Or.inl (mem_biUnion hp' ⟨x,hs',rfl⟩)
  · push_neg at h
    obtain ⟨k,hk⟩ := h
    exact Or.inr (mem_iUnion.mpr ⟨k,x,⟨hx,hk⟩,rfl⟩)

end OrbitPeel

#print axioms OrbitPeel.encode_past
#print axioms OrbitPeel.count_pasts
