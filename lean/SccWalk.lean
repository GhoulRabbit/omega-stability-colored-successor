import SccBasis

namespace Scc
open Module LinearMap
open scoped Classical
noncomputable section
variable {E V : Type}

structure Graph (E V : Type) where
  src : E → V
  dst : E → V

namespace Graph
variable (G : Graph E V)

def Walk : V → List E → V → Prop
  | x, [], y => x = y
  | x, e :: p, y => x = G.src e ∧ Walk (G.dst e) p y

def Strong := ∀ x y : V, ∃ p, G.Walk x p y

theorem cut {x y : V} {p q : List E} (h : G.Walk x (p ++ q) y) :
    ∃ z, G.Walk x p z ∧ G.Walk z q y := by
  induction p generalizing x with
  | nil => exact ⟨x,rfl,h⟩
  | cons e p ih =>
    obtain ⟨he,hp⟩ := h
    obtain ⟨z,hl,hr⟩ := ih hp
    exact ⟨z,⟨he,hl⟩,hr⟩

variable [Fintype E]

def boundary : (E → ℚ) →ₗ[ℚ] (V → ℚ) :=
  onBasis fun e => atom (G.dst e) - atom (G.src e)

theorem flux {x y : V} {p : List E} (h : G.Walk x p y) :
    G.boundary (weight p) = atom y - atom x := by
  induction p generalizing x with
  | nil =>
    change x = y at h
    rw [h, nil_weight, map_zero, sub_self]
  | cons e p ih =>
    obtain ⟨hx,hp⟩ := h
    have h0 : G.boundary (atom e) = atom (G.dst e) - atom (G.src e) :=
      on_atom (fun k => atom (G.dst k) - atom (G.src k)) e
    rw [hx, cons_weight, map_add, h0, ih hp, add_comm, sub_add_sub_cancel]

def Maps (f : V → V) (p : E → List E) :=
  ∀ e, G.Walk (f (G.src e)) (p e) (f (G.dst e))

variable [Fintype V]

def push (f : V → V) : Op V := onBasis fun v => atom (f v)

theorem push_atom (f : V → V) (v : V) : push f (atom v) = atom (f v) :=
  on_atom (fun k => atom (f k)) v

theorem commute {f : V → V} {p : E → List E} (hp : G.Maps f p) (x : E → ℚ) :
    G.boundary (readPaths p x) = push f (G.boundary x) := by
  suffices e : G.boundary.comp (readPaths p) = (push f).comp G.boundary from
    LinearMap.congr_fun e x
  apply op_ext
  intro i
  have hi : G.boundary (atom i) = atom (G.dst i) - atom (G.src i) :=
    on_atom (fun k => atom (G.dst k) - atom (G.src k)) i
  rw [LinearMap.comp_apply, LinearMap.comp_apply, read_atom, G.flux (hp i),
      hi, map_sub, push_atom, push_atom]

theorem commute_power {f : V → V} {p : E → List E} (hp : G.Maps f p)
    (x : E → ℚ) (n : ℕ) :
    G.boundary ((readPaths p ^ n) x) = (push f ^ n) (G.boundary x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ' (push f), Module.End.mul_apply, Module.End.mul_apply,
      G.commute hp, ih]
end Graph
end
end Scc
#print axioms Scc.Graph.cut
#print axioms Scc.Graph.flux
#print axioms Scc.Graph.push_atom
#print axioms Scc.Graph.commute
#print axioms Scc.Graph.commute_power
