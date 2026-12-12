import OrbitWidth
/-! The first difference counts special words, with multiplicity one for binary tapes. -/
open Set
namespace OrbitPeel
open scoped Classical
noncomputable def factors (X : Space) (n : ℕ) : Finset (Fin (n+1) → Bool) :=
  Finset.univ.filter fun w => ∃ x ∈ X, view n x 0 = w
noncomputable def follow (X : Space) (n : ℕ) (b : Bool) : Finset (Fin (n+1) → Bool) :=
  Finset.univ.filter fun w => ∃ x ∈ X, view n x 0 = w ∧ x 1 = b
noncomputable def complexity (X : Space) (n : ℕ) := (factors X n).card

theorem factors_union (X : Space) (n : ℕ) :
    factors X n = follow X n false ∪ follow X n true := by
  ext w
  simp only [factors,follow,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
  constructor
  · rintro ⟨x,hx,e⟩
    cases h : x 1 with
    | false => exact Or.inl ⟨x,hx,e,h⟩
    | true => exact Or.inr ⟨x,hx,e,h⟩
  · rintro (⟨x,hx,e,_⟩|⟨x,hx,e,_⟩) <;> exact ⟨x,hx,e⟩

theorem special_inter {X : Space} {n : ℕ} {w : Fin (n+1) → Bool} :
    special X n w ↔ w ∈ follow X n false ∩ follow X n true := by
  simp only [special,follow,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨x,hx,y,hy,e,f,h⟩
    cases a : x 1 <;> cases b : y 1 <;> simp [a,b] at h
    · exact ⟨⟨x,hx,e,a⟩,⟨y,hy,f,b⟩⟩
    · exact ⟨⟨y,hy,f,b⟩,⟨x,hx,e,a⟩⟩
  · rintro ⟨⟨x,hx,e,a⟩,⟨y,hy,f,b⟩⟩
    exact ⟨x,hx,y,hy,e,f,by simp [a,b]⟩

noncomputable def addLetter {n : ℕ} (b : Bool) (w : Fin (n+1) → Bool) : Fin (n+2) → Bool := Fin.cases b w

theorem addLetter_eq (n : ℕ) (x : Tape) :
    addLetter (x 1) (view n x 0) = view (n+1) x 1 := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [addLetter,view]
  · simp only [addLetter,Fin.cases_succ,view,Fin.val_succ,Nat.cast_add,Nat.cast_one]
    congr 1
    omega

theorem addLetter_inj {n : ℕ} (b : Bool) : Function.Injective (addLetter (n:=n) b) := by
  intro u v e
  funext i
  simpa [addLetter] using congrFun e i.succ

theorem factors_succ {X : Space} (hi : Inv X) (n : ℕ) :
    factors X (n+1) = (follow X n false).image (addLetter false) ∪
                        (follow X n true).image (addLetter true) := by
  ext w
  simp only [factors,follow,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,
    Finset.mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    let y := shift (-1) x
    have e : addLetter (y 1) (view n y 0) = view (n+1) x 0 := by
      rw [addLetter_eq]
      simp [y,view_shift]
    cases a : y 1 with
    | false => exact Or.inl ⟨_,⟨y,hi hx _,rfl,a⟩,a ▸ e⟩
    | true => exact Or.inr ⟨_,⟨y,hi hx _,rfl,a⟩,a ▸ e⟩
  · rintro (⟨_,⟨x,hx,rfl,a⟩,rfl⟩|⟨_,⟨x,hx,rfl,a⟩,rfl⟩) <;>
      exact ⟨_,hi hx 1,by rw [view_shift,zero_add,← a,addLetter_eq]⟩

theorem growth {X : Space} (hi : Inv X) (n : ℕ) :
    complexity X n + (follow X n false ∩ follow X n true).card = complexity X (n+1) := by
  have hd : Disjoint ((follow X n false).image (addLetter false))
      ((follow X n true).image (addLetter true)) := by
    rw [Finset.disjoint_left]
    intro w h g
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨v,_,e⟩ := Finset.mem_image.mp g
    simpa [addLetter] using congrFun e 0
  rw [complexity,complexity,factors_union,Finset.card_union_add_card_inter,
    factors_succ hi,Finset.card_union_of_disjoint hd,Finset.card_image_of_injective _ (addLetter_inj _),
    Finset.card_image_of_injective _ (addLetter_inj _)]

theorem thin_growth {X : Space} (hi : Inv X) {N : ℕ → ℕ} {b : ℕ}
    (hg : ∀ k, complexity X (N k+1) ≤ complexity X (N k) + b) : thin X N b := by
  intro k
  refine ⟨follow X (N k) false ∩ follow X (N k) true,?_,fun _ h => special_inter.mp h⟩
  exact Nat.le_of_add_le_add_left ((growth hi (N k)).le.trans (hg k))

end OrbitPeel

#print axioms OrbitPeel.factors_union
#print axioms OrbitPeel.special_inter
#print axioms OrbitPeel.addLetter_eq
#print axioms OrbitPeel.addLetter_inj
#print axioms OrbitPeel.factors_succ
#print axioms OrbitPeel.growth
#print axioms OrbitPeel.thin_growth
