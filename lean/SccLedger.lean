import SccCap
import SccRank
import SccLost
import SccCycle

/-! Surplus of returning edges over fixed vertices on one retained component. -/
namespace Scc
open Module LinearMap
open scoped Classical
noncomputable section
variable {E V : Type} [Fintype E] [Fintype V]

def returns (p : E → List E) := Fintype.card (Loops (hit (readPaths p)))
def retained (f : V → V) := Fintype.card (Fixed f)

namespace Graph
variable (G : Graph E V)

structure Pair (p q : E → List E) (f g : V → V) : Prop where
  outer : G.Maps f p
  inner : G.Maps g q
  vertices : Nested f g
  absorb : Below (readPaths p) (readPaths q)
  first : Same (readPaths p * readPaths p) (readPaths p)
  last : Same (readPaths q * readPaths q) (readPaths q)
  thin₁ : Quiet (readPaths p)
  thin₂ : Quiet (readPaths q)

abbrev high (p : E → List E) := readPaths p ^ finrank ℚ (E → ℚ)

theorem ledger [Nonempty V] (hs : G.Strong)
    {p q : E → List E} {f g : V → V} (h : G.Pair p q f g) :
    returns q + retained f ≤ returns p + retained g ∧
    (∀ w ∈ deep (readPaths p), G.boundary w = 0 →
      ∀ b, w b ≠ 0 →
        (∀ d, hit (readPaths q) d d → hit (readPaths q) b d → w d = 0) →
          returns q + retained f < returns p + retained g) := by
  have ap := read_pos p
  have aq := read_pos q
  have hp := quiet_thin ap (read_counts p) h.first h.thin₁
  have hq := quiet_thin aq (read_counts q) h.last h.thin₂
  have al := h.absorb.absL ap aq
  have ar := h.absorb.absR ap aq
  have hl := loop_lift ap aq hq ar (fun i => (h.absorb.left.one i i).mpr)
  let n := finrank ℚ (E → ℚ)
  have acc := exact_comp ap aq (read_unit h.thin₁) (read_unit h.thin₂) hq al ar hl n
  have hr : range (high p * readPaths q) ≤ deep (readPaths p) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨readPaths q x, rfl⟩

  obtain ⟨hw,hd⟩ := rank_budget (B := G.lostFlux f g) hp hq ap.follows acc hr
    (fun i => by
      obtain ⟨x,hx,he⟩ := G.lift_lost hs h.outer h.vertices i
      refine ⟨x,hx,?_⟩
      rw [he]
      ext j
      by_cases hji : j = i <;> simp [Pi.single_apply,hji]) (G.lose_zero h.outer h.inner h.vertices n)
  have hk := count_fixed h.vertices
  unfold returns retained
  constructor
  · omega
  intro w hm h0 b hb he
  have hz : G.lostFlux f g w = 0 := by
    funext i
    exact congrFun h0 i.val
  have hn := hq.separate (follow_comp ap aq al n) acc hb he
  have hlt := hd w hm hz hn
  omega

theorem monotone [Nonempty V] (hs : G.Strong)
    {p q : E → List E} {f g : V → V} (h : G.Pair p q f g) :
    returns q + retained f ≤ returns p + retained g :=
  (G.ledger hs h).1

end Graph
end
end Scc
#print axioms Scc.Graph.ledger
#print axioms Scc.Graph.monotone
