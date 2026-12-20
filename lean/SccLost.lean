import SccWalk

namespace Scc
open Module LinearMap
open scoped Classical
noncomputable section
variable {E V : Type}

abbrev Fixed (f : V → V) := {v // f v = v}
abbrev Lost (f g : V → V) := {v // f v = v ∧ g v ≠ v}

structure Nested (f g : V → V) : Prop where
  stable : ∀ v, g (g v) = g v
  include_range : ∀ v, f (g v) = g v

namespace Graph
variable [Fintype V] [Fintype E]
variable (G : Graph E V)

def lostFlux (f g : V → V) : (E → ℚ) →ₗ[ℚ] (Lost f g → ℚ) :=
  { toFun := fun x d => G.boundary x d.val
    map_add' := by intro x y; rw [map_add]; rfl
    map_smul' := by intro a x; rw [map_smul]; rfl }

omit [Fintype E] in
theorem fixed_atom {f : V → V} {x : V} (h : f x = x) (n : ℕ) :
    (push f ^ n) (atom x) = atom x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, push_atom, h]

theorem lift_lost [Nonempty V] (hs : G.Strong)
    {p : E → List E} {f g : V → V}
    (hf : G.Maps f p) (hfg : Nested f g) (d : Lost f g) :
    ∃ x ∈ deep (readPaths p), G.lostFlux f g x = Pi.single d 1 := by
  obtain ⟨u⟩ := ‹Nonempty V›
  obtain ⟨l,hl⟩ := hs (g u) d.val
  let n := finrank ℚ (E → ℚ)
  refine ⟨(readPaths p ^ n) (weight l), ⟨weight l,rfl⟩, ?_⟩
  funext i
  change G.boundary ((readPaths p ^ n) (weight l)) i.val = _
  rw [G.commute_power hf, G.flux hl, map_sub, fixed_atom d.property.1,
    fixed_atom (hfg.include_range u)]
  have hn : i.val ≠ g u := by
    intro he
    exact i.property.2 (by rw [he,hfg.stable])
  by_cases hi : i = d
  · subst i
    simp [atom,Pi.single_apply,hn,Ne.symm hn]
  · have hne : i.val ≠ d.val := fun h => hi (Subtype.ext h)
    simp [atom, Pi.single_apply, hi, hn, hne, Ne.symm hn, Ne.symm hne, Ne.symm hi]

theorem lose_zero {f g : V → V} {p q : E → List E}
    (hp : G.Maps f p) (hq : G.Maps g q) (hfg : Nested f g) (n : ℕ)
    (x : E → ℚ) :
    G.lostFlux f g ((readPaths p ^ n * readPaths q) x) = 0 := by
  suffices h : (G.lostFlux f g).comp (readPaths p ^ n * readPaths q) = 0 from
    LinearMap.congr_fun h x
  apply op_ext
  intro i
  funext d
  change G.boundary ((readPaths p ^ n) (readPaths q (atom i))) d.val = 0
  rw [G.commute_power hp, read_atom, G.flux (hq i),
    map_sub, fixed_atom (hfg.include_range _), fixed_atom (hfg.include_range _)]
  have hn : ∀ v, d.val ≠ g v := by
    intro v he
    exact d.property.2 (by rw [he,hfg.stable])
  simp [atom, Pi.single_apply,hn, fun u => Ne.symm (hn u)]
end Graph

theorem count_fixed [Fintype V] {f g : V → V} (h : Nested f g) :
    Fintype.card (Fixed g) + Fintype.card (Lost f g) = Fintype.card (Fixed f) := by
  let P := fun v : Fixed f => g v.val = v.val
  let a : {v : Fixed f // P v} ≃ Fixed g :=
    { toFun := fun v => ⟨v.val.val,v.property⟩
      invFun := fun v => ⟨⟨v.val, by
        have hg := h.include_range v.val
        rwa [v.property] at hg⟩,v.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let b : {v : Fixed f // ¬P v} ≃ Lost f g :=
    { toFun := fun v => ⟨v.val.val,v.val.property,v.property⟩
      invFun := fun v => ⟨⟨v.val,v.property.1⟩,v.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_congr a, ← Fintype.card_congr b]
  rw [← Fintype.card_sum]
  exact Fintype.card_congr (Equiv.sumCompl P)

end
end Scc
#print axioms Scc.Graph.fixed_atom
#print axioms Scc.Graph.lift_lost
#print axioms Scc.Graph.lose_zero
#print axioms Scc.count_fixed
