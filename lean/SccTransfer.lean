import Mathlib.Tactic.Choose
import SccStrict

/-! Moving a return to a different object by exchanging two factors. -/
namespace Scc
open scoped Classical
noncomputable section
variable {E D V W : Type}

def joinPath (A : E → List D) (B : D → List E) (i : E) :=
  (A i).flatMap B

theorem once {A : E → List D} {B : D → List E} {i k : E} :
    k ∈ joinPath A B i ↔ ∃ j ∈ A i, k ∈ B j :=
  List.mem_flatMap

theorem lift_count {i : E} {j : D} {p : List E}
    (A : E → List D) (h : j ∈ A i) :
    p.count i ≤ (p.flatMap A).count j := by
  have hpos := List.count_pos_iff.mpr h
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [List.flatMap_cons, List.count_append]
    by_cases he : a = i
    · subst a
      rw [List.count_cons_self]
      omega
    · rw [List.count_cons_of_ne he]
      omega


theorem exchange {A : E → List D} {B : D → List E} {i : E} {j : D}
    (hi : j ∈ A i) (hj : i ∈ B j) :
    (joinPath A B i).count i ≤ (joinPath B A j |>.flatMap (joinPath B A)).count j := by
  refine (lift_count (p := joinPath A B i) A hi).trans ?_
  obtain ⟨p,q,hpq⟩ := List.append_of_mem hj
  unfold joinPath
  rw [hpq]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_assoc, List.count_append]
  omega

theorem hit_iff_mem [Fintype E] (p : E → List E) (i j : E) :
    hit (readPaths p) i j ↔ i ∈ p j := by
  rw [hit, read_coeff]
  exact (Nat.cast_pos (α := ℚ)).trans List.count_pos_iff


variable [Fintype E] [Fintype D]

theorem trace_composite (p : E → List E) (l : List E) :
    readPaths p (weight l) = weight (l.flatMap p) := by
  induction l with
  | nil => simp [nil_weight]
  | cons a l ih =>
    rw [cons_weight,map_add,read_atom,ih,List.flatMap_cons]
    funext i
    simp [weight,List.count_append]

theorem closed_twice {p : E → List E}
    (h : Same (readPaths p * readPaths p) (readPaths p))
    (hq : Quiet (readPaths p)) (i : E) :
    ((p i).flatMap p).count i < 2 := by
  have hn := mt (h.two i i).mp (hq i)
  rw [doubled,coeff,Module.End.mul_apply,read_atom,trace_composite,weight] at hn
  exact_mod_cast (not_le.mp hn)


theorem move_thin {A : E → List D} {B : D → List E}
    (h : Same (readPaths (joinPath B A) * readPaths (joinPath B A))
      (readPaths (joinPath B A)))
    (hq : Quiet (readPaths (joinPath B A))) :
    Quiet (readPaths (joinPath A B)) := by
  intro i hd
  rw [doubled,read_coeff] at hd
  have h2 : 2 ≤ (joinPath A B i).count i := by exact_mod_cast hd
  obtain ⟨j,hi,hj⟩ := once.mp
    (List.count_pos_iff.mp (show 0 < (joinPath A B i).count i from by omega))
  exact Nat.not_le.mpr (closed_twice h hq j) (h2.trans (exchange hi hj))


theorem move_returns {A : E → List D} {B : D → List E}
    (h : Same (readPaths (joinPath A B) * readPaths (joinPath A B))
      (readPaths (joinPath A B)))
    (hq : Quiet (readPaths (joinPath A B))) :
    returns (joinPath A B) ≤ returns (joinPath B A) := by
  have hs := quiet_thin (read_pos _) (read_counts _) h hq
  let L := Loops (hit (readPaths (joinPath A B)))
  have hm : ∀ i : L, ∃ j, j ∈ A i.val ∧ i.val ∈ B j :=
    fun i => once.mp ((hit_iff_mem _ _ _).mp i.property)
  choose m hm' using hm
  let g : L → Loops (hit (readPaths (joinPath B A))) :=
    fun i => ⟨m i,(hit_iff_mem _ _ _).mpr
      (once.mpr ⟨i.val,(hm' i).2,(hm' i).1⟩)⟩
  apply Fintype.card_le_of_injective g
  intro i k he
  have hmk : m i = m k := congrArg Subtype.val he
  refine Subtype.ext (hs.anti ?_ ?_)
  · apply (hit_iff_mem _ _ _).mpr
    exact once.mpr ⟨m i,hmk.symm ▸ (hm' k).1,(hm' i).2⟩
  · apply (hit_iff_mem _ _ _).mpr
    exact once.mpr ⟨m k,hmk ▸ (hm' i).1,(hm' k).2⟩

variable [Fintype V] [Fintype W]
theorem move_vertices (a : V → W) (b : W → V) :
    retained (b ∘ a) ≤ retained (a ∘ b) := by
  let f : Fixed (b ∘ a) → Fixed (a ∘ b) :=
    fun v => ⟨a v.val, congrArg a v.property⟩
  apply Fintype.card_le_of_injective f
  intro i j h
  exact Subtype.ext (i.property.symm.trans
    ((congrArg b (congrArg Subtype.val h)).trans j.property))

end
end Scc
#print axioms Scc.once
#print axioms Scc.lift_count
#print axioms Scc.exchange
#print axioms Scc.hit_iff_mem
#print axioms Scc.trace_composite
#print axioms Scc.closed_twice
#print axioms Scc.move_thin
#print axioms Scc.move_returns
#print axioms Scc.move_vertices
