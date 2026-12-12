import OrbitDerivative
/-! The first disagreement at the boundary of a long periodic patch. -/
open Set Topology
namespace OrbitPeel

def dir (d : Bool) (i : ℤ) : ℤ := if d then i else -i

def Fringe (d : Bool) (n : ℕ) (x y : Tape) : Prop :=
  x 0 ≠ y 0 ∧ ∀ i : ℕ, 0 < i → i ≤ n → x (dir d i) = y (dir d i)

def Tail (d : Bool) (x y : Tape) : Prop :=
  ∃ k : ℤ, ∀ i : ℤ, k ≤ i → x (dir d i) = y (dir d i)

theorem dir_add (d : Bool) (i j : ℤ) : dir d (i+j) = dir d i + dir d j := by
  cases d <;> simp [dir]
  omega

@[simp] theorem dir_dir (d : Bool) (i : ℤ) : dir d (dir d i) = i := by
  cases d <;> simp [dir]

theorem fringe_mono {x y : Tape} {d : Bool} {n m : ℕ} (h : Fringe d n x y)
    (e : m ≤ n) : Fringe d m x y :=
  ⟨h.1,fun i hi hl => h.2 i hi (le_trans hl e)⟩

theorem zoom {x y : Tape} {n : ℕ} (hn : x ≠ y)
    (h : ∀ i : ℤ, - (n:ℤ) ≤ i → i ≤ n → x i = y i) :
    ∃ d t, Fringe d n (shift t x) (shift t y) := by
  classical
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  have e : ∃ d : Bool, ∃ m : ℕ, x (dir d m) ≠ y (dir d m) := by
    by_cases he : 0 ≤ j
    · exact ⟨true,j.toNat,by simpa [dir,he] using hj⟩
    · have hb : 0 ≤ -j := by omega
      exact ⟨false,(-j).toNat,by rw [Int.toNat_of_nonneg hb]; simpa [dir] using hj⟩
  obtain ⟨d,hd⟩ := e
  let m := Nat.find hd
  have hm : x (dir d m) ≠ y (dir d m) := Nat.find_spec hd
  have gt : n < m := by
    apply lt_of_not_ge
    intro hle
    apply hm
    apply h <;> cases d <;> simp [dir] <;> omega
  refine ⟨!d,dir d m,?_,?_⟩
  · simpa [shift] using hm
  · intro i hi hle
    have hlt : m-i < Nat.find hd := by change m-i < m; omega
    have heq := not_not.mp (Nat.find_min hd hlt)
    have ar : dir (!d) i + dir d m = dir d (↑(m-i) : ℤ) := by
      cases d <;> simp [dir] <;> omega
    simp only [shift,ar]
    exact heq

theorem far_fringe {X : Space} (hi : Inv X) {x : Tape} (hx : x ∈ D X) (n : ℕ) :
    ∃ d, ∃ u ∈ orb x, ∃ v ∈ X, Fringe d n u v := by
  classical
  let F := Finset.Icc (-(n:ℤ)) (n:ℤ)
  have he : x ∈ cyl (agrees F x) := agrees_iff.mpr (fun _ _ => rfl)
  have hs := D_iff.mp hx _ he
  have hn : ∃ y ∈ cyl (agrees F x) ∩ X, x ≠ y := by
    by_contra! h
    exact hs ((finite_singleton x).subset fun y hy => (h y hy).symm)
  obtain ⟨y,⟨hy,hY⟩,hne⟩ := hn
  obtain ⟨d,t,hf⟩ := zoom (n := n) hne fun i ha hb =>
    (agrees_iff.mp hy i (Finset.mem_Icc.mpr ⟨ha,hb⟩)).symm
  exact ⟨d,_,⟨t,rfl⟩,_,hi hY t,hf⟩

theorem fringe_closed (d : Bool) (n : ℕ) :
    IsClosed {z : Tape × Tape | Fringe d n z.1 z.2} := by
  let E := fun i : ℤ => {z : Tape × Tape | z.1 i = z.2 i}
  have hE : ∀ i, IsClopen (E i) := by
    intro i
    have h : Continuous (fun z : Tape × Tape => (z.1 i,z.2 i)) :=
      ((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd)
    exact ⟨(isClosed_discrete {a : Bool × Bool | a.1 = a.2}).preimage h,
      (isOpen_discrete {a : Bool × Bool | a.1 = a.2}).preimage h⟩
  have e : {z : Tape × Tape | Fringe d n z.1 z.2} =
      (E 0)ᶜ ∩ ⋂ i : ℕ, ⋂ (_ : 0 < i), ⋂ (_ : i ≤ n), E (dir d i) := by
    ext z
    simp [E,Fringe]
  rw [e]
  exact (hE 0).2.isClosed_compl.inter (isClosed_iInter fun i =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => (hE (dir d i)).1)

theorem boundary {X : Space} (hc : IsClosed X) (hi : Inv X)
    {x : Tape} (hx : x ∈ D X) (hf : (orb x).Finite) :
    ∃ d, ∃ u ∈ orb x, ∃ v ∈ X, u ≠ v ∧ Tail d u v := by
  let P := fun d n => ∃ u ∈ orb x, ∃ v ∈ X, Fringe d n u v
  have hd : ∃ d, ∀ n, P d n := by
    by_contra! noth
    choose k hk using noth
    obtain ⟨d,u,hu,v,hv,hf'⟩ := far_fringe hi hx (max (k true) (k false))
    exact hk d ⟨u,hu,v,hv,fringe_mono hf' (by cases d <;> simp)⟩
  obtain ⟨d,hd⟩ := hd
  let T := fun n => {z : Tape × Tape | Fringe d n z.1 z.2}
  have h : ∀ I : Finset ℕ, ((orb x ×ˢ X) ∩ ⋂ n ∈ I, T n).Nonempty := by
    intro I
    obtain ⟨N,hN⟩ := I.exists_le
    obtain ⟨u,hu,v,hv,hf'⟩ := hd N
    exact ⟨(u,v),⟨hu,hv⟩,mem_iInter₂.mpr (fun i hit => fringe_mono hf' (hN i hit))⟩
  obtain ⟨⟨u,v⟩,⟨hu,hv⟩,hh⟩ := (hf.isClosed.prod hc).isCompact.inter_iInter_nonempty
    T (fringe_closed d) h
  have hh' : ∀ i, Fringe d i u v := mem_iInter.mp hh
  refine ⟨d,u,hu,v,hv,fun he => (hh' 0).1 (congrFun he 0),1,?_⟩
  intro i hi'
  have he := (hh' i.toNat).2 i.toNat (by omega) le_rfl
  rwa [Int.toNat_of_nonneg (by omega : 0 ≤ i)] at he

end OrbitPeel

#print axioms OrbitPeel.dir_add
#print axioms OrbitPeel.dir_dir
#print axioms OrbitPeel.fringe_mono
#print axioms OrbitPeel.zoom
#print axioms OrbitPeel.far_fringe
#print axioms OrbitPeel.fringe_closed
#print axioms OrbitPeel.boundary
