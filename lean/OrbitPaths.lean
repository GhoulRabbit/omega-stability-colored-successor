import OrbitTiles
/-! Every infinite path is realized. The code fixes a whole past. -/
open Set
namespace OrbitPeel

def offset (p : Route) : ℕ → ℕ
  | 0 => (p 0).2
  | k+1 => (p (k+1)).2 + offset p k

def room (X : Space) (N : ℕ → ℕ) (p : Route) (k : ℕ) : Space :=
  Cell X (N k) (p k).1 (offset p k)

def sees (X : Space) (N : ℕ → ℕ) (p : Route) (x : Tape) : Prop :=
  ∀ k, x ∈ room X N p k

theorem occupied {X : Space} (hi : Inv X) {N : ℕ → ℕ} (hm : Monotone N)
    {p : Route} (hp : p ∈ paths (towers X N)) (k : ℕ) :
    (room X N p k).Nonempty := by
  induction k with
  | zero => exact hp.1
  | succ k ih =>
    rw [room,offset]
    exact extend_cell hi (hp.2 k) (hm (Nat.le_succ k)) ih

theorem realize {X : Space} (hc : IsClosed X) (hi : Inv X)
    {N : ℕ → ℕ} (hm : Monotone N) {p : Route} (hp : p ∈ paths (towers X N)) :
    ∃ x ∈ X, sees X N p x := by
  have sub : Antitone (room X N p) := by
    apply antitone_nat_of_succ_le
    intro k
    rw [room,offset]
    exact refine_cell hi (hp.2 k) (hm (Nat.le_succ k)) (occupied hi hm hp k)
  have cl : ∀ k, IsClosed (room X N p k) := fun _ => closed_cell hc _ _ _
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (room X N p) (fun i j => ⟨max i j,sub (le_max_left i j),sub (le_max_right i j)⟩)
    (occupied hi hm hp) (fun k => (cl k).isCompact) cl
  have hv : sees X N p x := mem_iInter.mp hx
  exact ⟨x,(hv 0).1,hv⟩

theorem nearer {X : Space} {n d i : ℕ} {x : Tape}
    (h : Span X n x (-(d:ℤ)) d) (hm : mark X n x (-(i:ℤ))) : d ≤ i := by
  by_contra! hlt
  apply h.2 (d-i) (by omega) (by omega)
  rwa [show -(d:ℤ) + ↑(d-i) = -(i:ℤ) by omega]

theorem unique_path {X : Space} {N : ℕ → ℕ} {x : Tape} {p q : Route}
    (h : sees X N p x) (g : sees X N q x) : p = q := by
  have he : ∀ k, offset p k = offset q k := fun k => le_antisymm
    (nearer (h k).2.1 (g k).2.1.1) (nearer (g k).2.1 (h k).2.1.1)
  funext k
  apply Prod.ext
  · have a := (h k).2.2
    rw [he k] at a
    exact a.symm.trans (g k).2.2
  · cases k with
    | zero => exact he 0
    | succ k =>
      have a := he (k+1)
      rw [offset,offset,he k] at a
      exact Nat.add_right_cancel a

def past (x : Tape) : ℕ → Bool := fun i => x (-(i:ℤ))

theorem same_past {X : Space} (hi : Inv X) {N : ℕ → ℕ} (hs : StrictMono N)
    {p : Route} {x y : Tape} (hx : sees X N p x) (hy : sees X N p y) : past x = past y := by
  funext i
  have h := view_iff.mp (cell_past hi (hx i) (hy i)) i (hs.id_le i)
  simpa [past] using h

theorem paths_countable {X : Space} (hc : IsClosed X) (hi : Inv X) (h : X.Countable)
    {N : ℕ → ℕ} (hm : Monotone N) : (paths (towers X N)).Countable := by
  let f : Tape → Set Route := fun x => {p | sees X N p x}
  have hh : (⋃ x ∈ X, f x).Countable :=
    h.biUnion fun x _ => (show (f x).Subsingleton from fun _ a _ b => unique_path a b).countable
  apply hh.mono
  intro p hp
  obtain ⟨x,hx,hev⟩ := realize hc hi hm hp
  exact mem_biUnion hx hev

end OrbitPeel

#print axioms OrbitPeel.occupied
#print axioms OrbitPeel.realize
#print axioms OrbitPeel.nearer
#print axioms OrbitPeel.unique_path
#print axioms OrbitPeel.same_past
#print axioms OrbitPeel.paths_countable
