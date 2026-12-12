import OrbitWindow
/-! Diagrams with a bounded number of vertices but countably many parallel edges. -/
open Set Topology Filter
namespace OrbitPeel
abbrev Node := ℕ × ℕ
abbrev Route := ℕ → Node

structure Diagram where
  root : Node → Prop
  step : ℕ → ℕ → Node → Prop

def paths (G : Diagram) : Set Route :=
  {p | G.root (p 0) ∧ ∀ i, G.step i (p i).1 (p (i+1))}

def narrow (G : Diagram) (w : ℕ) : Prop :=
  ∀ i, ∃ F : Finset ℕ, F.card ≤ w ∧ ∀ p ∈ paths G, (p i).1 ∈ F

def StableTail (p q : Route) : Prop := ∃ k : ℕ, ∀ i ≥ k, p i = q i

def Rigid (G : Diagram) (p : Route) (n : ℕ) : Prop :=
  ∀ q ∈ paths G, (∀ i ≤ n, p i = q i) → StableTail p q → p = q

def Diamonds (G : Diagram) : Prop := ∃ p ∈ paths G, ∀ n, ¬ Rigid G p n

def splice (q p : Route) (k : ℕ) : Route := fun i => if i ≤ k then q i else p i

theorem splice_mem {G : Diagram} {p q : Route} (hp : p ∈ paths G) (hq : q ∈ paths G)
    {k : ℕ} (he : (q k).1 = (p k).1) : splice q p k ∈ paths G := by
  constructor
  · simpa [splice] using hq.1
  intro i
  rcases lt_trichotomy i k with h|h|h
  · simpa [splice,h.le,show i+1 ≤ k by omega] using hq.2 i
  · subst i
    simp [splice,he,hp.2]
  · simpa [splice,not_le.mpr h,not_le.mpr (show k < i+1 by omega)] using hp.2 i

theorem no_rejoin {G : Diagram} {p q : Route} (hp : p ∈ paths G) (hq : q ∈ paths G)
    {n : ℕ} (hr : Rigid G p n) (hs : ∀ i ≤ n, p i = q i)
    {k : ℕ} (hn : n ≤ k) (he : (q k).1 = (p k).1) : ∀ i ≤ k, p i = q i := by
  have hh : p = splice q p k := by
    apply hr _ (splice_mem hp hq he)
    · intro i hi
      simp [splice,show i ≤ k by omega,hs i hi]
    · exact ⟨k+1,fun i hi => by simp [splice,show ¬i ≤ k by omega]⟩
  intro i hi
  simpa [splice,hi] using congrFun hh i

def fixedRoutes (G : Diagram) (n : ℕ) (b : Fin (n+1) → Node) : Set Route :=
  {p | p ∈ paths G ∧ Rigid G p n ∧ ∀ i : Fin (n+1), p i.val = b i}

theorem fixed_finite {G : Diagram} {w : ℕ} (hw : narrow G w)
    (n : ℕ) (b : Fin (n+1) → Node) : (fixedRoutes G n b).Finite := by
  by_contra hi
  let e := Set.Infinite.natEmbedding (fixedRoutes G n b) hi
  let p : Fin (w+1) → Route := fun a => (e a.val).val
  have hm : ∀ a, p a ∈ fixedRoutes G n b := fun a => (e a.val).property
  have hin : Function.Injective p := fun _ _ h => Fin.ext (e.injective (Subtype.ext h))
  have hh : ∀ ij : Fin (w+1) × Fin (w+1), ∃ k, ij.1 ≠ ij.2 →
      p ij.1 k ≠ p ij.2 k := by
    rintro ⟨i,j⟩
    by_cases h : i = j
    · exact ⟨0,fun h' => (h' h).elim⟩
    obtain ⟨k,hk⟩ := Function.ne_iff.mp (fun he => h (hin he) : p i ≠ p j)
    exact ⟨k,fun _ => hk⟩
  choose k hk using hh
  obtain ⟨K,hK⟩ := (Set.finite_range k).bddAbove
  obtain ⟨F,hF,hmem⟩ := hw (max n K)
  let f : Fin (w+1) → ↥F := fun i => ⟨(p i (max n K)).1,hmem _ (hm i).1⟩
  have hf : Function.Injective f := by
    intro i j he
    have hs : ∀ t ≤ n, p i t = p j t := by
      intro t ht
      let a : Fin (n+1) := ⟨t,by omega⟩
      exact ((hm i).2.2 a).trans ((hm j).2.2 a).symm
    have hu := no_rejoin (hm i).1 (hm j).1 (hm i).2.1 hs (le_max_left n K)
      (congrArg Subtype.val he.symm)
    by_contra hn
    exact hk (i,j) hn (hu _ (le_trans (hK ⟨(i,j),rfl⟩) (le_max_right n K)))
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe,Fintype.card_fin] at hcard
  omega

theorem countable_no_diamonds {G : Diagram} {w : ℕ} (hw : narrow G w)
    (hn : ¬ Diamonds G) : (paths G).Countable := by
  have h : (⋃ n : ℕ, ⋃ b : Fin (n+1) → Node, fixedRoutes G n b).Countable :=
    countable_iUnion fun n => countable_iUnion fun b => (fixed_finite hw n b).countable
  apply h.mono
  intro p hp
  have hr : ∃ n, Rigid G p n := by
    by_contra! h'
    exact hn ⟨p,hp,h'⟩
  obtain ⟨n,h'⟩ := hr
  exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨fun i => p i.val,hp,h',fun _ => rfl⟩⟩

end OrbitPeel

#print axioms OrbitPeel.splice_mem
#print axioms OrbitPeel.no_rejoin
#print axioms OrbitPeel.fixed_finite
#print axioms OrbitPeel.countable_no_diamonds
