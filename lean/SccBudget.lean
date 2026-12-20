import SccStrict

namespace Scc
open scoped Classical
noncomputable section
variable {E V : Type} [Fintype E] [Fintype V]

def singletonPaths (e : E) : List E := [e]

theorem read_singleton : readPaths (singletonPaths (E := E)) = 1 := by
  apply op_ext
  intro i
  rw [read_atom, singletonPaths, cons_weight, nil_weight, add_zero]
  rfl

omit [Fintype E] in
theorem same_refl (P : Op E) : Same P P :=
  ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

theorem returns_singleton : returns (singletonPaths (E := E)) = Fintype.card E := by
  apply Fintype.card_congr
  exact { toFun := Subtype.val
          invFun := fun i => ⟨i,by simp [hit, read_coeff, singletonPaths]⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }

theorem retained_id : retained (id (α := V)) = Fintype.card V := by
  apply Fintype.card_congr
  exact { toFun := Subtype.val
          invFun := fun i => ⟨i,rfl⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }

namespace Graph
variable (G : Graph E V)

theorem budget [Nonempty V] (hs : G.Strong)
    {p : E → List E} {f : V → V} (hm : G.Maps f p)
    (hf : ∀ v, f (f v) = f v) (hi : Same (readPaths p * readPaths p) (readPaths p))
    (hq : Quiet (readPaths p)) :
    returns p + Fintype.card V ≤ Fintype.card E + retained f := by
  have hid : G.Maps id singletonPaths :=
    fun _ => ⟨rfl,rfl⟩
  have h : G.Pair singletonPaths p id f :=
    { outer := hid, inner := hm, vertices := ⟨hf, fun _ => rfl⟩
      absorb := by
        rw [read_singleton]
        exact ⟨by rw [one_mul]; exact same_refl _, by rw [mul_one]; exact same_refl _⟩
      first := by rw [read_singleton, one_mul]; exact same_refl _
      last := hi
      thin₁ := by
        intro i
        simp [doubled, read_coeff, singletonPaths]
      thin₂ := hq }
  simpa only [retained_id, returns_singleton] using G.monotone hs h

theorem two_edges {p : E → List E} {f : V → V}
    (pick : V → Bool → E)
    (source : ∀ v b, G.src (pick v b) = v)
    (inj : ∀ v, Function.Injective (pick v))
    (preserve : ∀ e, f (G.src e) = G.src e → ∃ l, p e = e :: l) :
    2 * retained f ≤ returns p := by
  let key : Fixed f × Bool → Loops (hit (readPaths p)) :=
    fun a => ⟨pick a.1.val a.2, by
      have h0 : f (G.src (pick a.1.val a.2)) = G.src (pick a.1.val a.2) := by
        rw [source]
        exact a.1.property
      obtain ⟨l,hl⟩ := preserve _ h0
      rw [hit,read_coeff,hl]
      simp
      exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one⟩
  have hk : Function.Injective key := by
    rintro ⟨v,b⟩ ⟨w,c⟩ he
    have he' : pick v.val b = pick w.val c := congrArg Subtype.val he
    have h : v = w := Subtype.ext (by simpa only [source] using congrArg G.src he')
    subst w
    rw [inj v.val he']
  simpa only [Fintype.card_prod, Fintype.card_bool, mul_comm, retained, returns] using
    Fintype.card_le_of_injective key hk

theorem nonzero [Nonempty V] {p : E → List E} {f : V → V}
    (hf : ∀ v, f (f v) = f v)
    (pick : V → Bool → E)
    (source : ∀ v b, G.src (pick v b) = v)
    (inj : ∀ v, Function.Injective (pick v))
    (preserve : ∀ e, f (G.src e) = G.src e → ∃ l, p e = e :: l) :
    retained f < returns p := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hn : 0 < retained f := Fintype.card_pos_iff.mpr ⟨⟨f v, hf _⟩⟩
  have := G.two_edges pick source inj preserve
  omega

end Graph
end
end Scc

#print axioms Scc.read_singleton
#print axioms Scc.returns_singleton
#print axioms Scc.retained_id
#print axioms Scc.Graph.budget
#print axioms Scc.Graph.two_edges
#print axioms Scc.same_refl
#print axioms Scc.Graph.nonzero
