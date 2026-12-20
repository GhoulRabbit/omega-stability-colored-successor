import SccLedger

namespace Scc.Graph
open Module LinearMap
open scoped Classical
noncomputable section
variable {E V : Type} [Fintype E] [Fintype V]

/-- On a common retained component, an intervening doubled return forces strict descent. -/
theorem strict (G : Graph E V) [Nonempty V] (hs : G.Strong)
    {p q u : E → List E} {f g k : V → V} (h : G.Pair p q f g)
    (hu : G.Maps k u)
    (ho : Below (readPaths p) (readPaths u))
    (hi : Below (readPaths u) (readPaths q))
    (he : Same (readPaths u * readPaths u) (readPaths u))
    (ha : ¬ Quiet (readPaths u)) :
    returns q + retained f < returns p + retained g := by
  obtain ⟨a,hda⟩ : ∃ a, doubled (readPaths u) a a := by
    by_contra! hn
    exact ha hn
  have hp := read_pos p
  have hn := read_pos u
  have hc := read_counts u
  have ht := quiet_thin hp (read_counts p) h.first h.thin₁
  have hr : hit (readPaths u) a a := lt_of_lt_of_le (by decide : (0 : ℚ) < 2) hda
  obtain ⟨b,hb,hab,hba⟩ := recurrent_in_class hp hn ht (ho.absR hp hn)
    (fun i j => (ho.left.one i j).mpr) hr
  have hd := double_reach hn hc (fun i j => (he.two i j).mp) hda hab hba
  obtain ⟨z,hz,hzb,hpos,hout⟩ := G.cycle_column hu hd
  let n := finrank ℚ (E → ℚ)
  let w := (readPaths p ^ n) z
  have hw : w ∈ deep (readPaths p) := ⟨z,rfl⟩
  have h0 : G.boundary w = 0 := by
    dsimp only [w]
    rw [G.commute_power h.outer, hz, map_zero]
  have hne : w b ≠ 0 := ne_of_gt (propagate hp hpos hzb hb n).2
  refine (G.ledger hs h).2 w hw h0 b hne ?_
  intro d hloop hbd
  have hdb := double_excludes hn (read_pos q) hc (read_counts q)
    (read_unit h.thin₂) (fun i j => (he.two i j).mp)
    (fun i j => (hi.left.two i j).mp) hd hloop hbd
  exact left_image hp (ho.absL hp hn) n hout d hdb

end
end Scc.Graph
#print axioms Scc.Graph.strict
