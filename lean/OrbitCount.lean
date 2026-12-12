import OrbitMarker
import OrbitPeel
/-! Low word complexity bounds the number of infinite orbits in a countable system. -/
open Set
namespace OrbitPeel

def block (n : ℕ) (x : Tape) : Fin n → Bool := fun i => x (i.val:ℤ)

def Weak (X : Space) (b : ℕ) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, ∃ F : Finset (Fin n → Bool),
    F.card ≤ b*n ∧ ∀ x ∈ X, block n x ∈ F

def longOrbits (X : Space) : Set Space := {A | A ∈ classes X ∧ A.Infinite}

theorem overlap {n K : ℕ} {x y : Tape} {a b : Fin (n-2*K)}
    (he : block n (shift (-((a.val:ℤ)+K)) x) = block n (shift (-((b.val:ℤ)+K)) y)) :
    Match x y K ((a.val:ℤ)-b.val) := by
  intro i hi hj
  let j : Fin n := ⟨(i + (a.val:ℤ) + K).toNat,by omega⟩
  have h := congrFun he j
  change x ((j.val:ℤ) + -((a.val:ℤ)+K)) = y ((j.val:ℤ) + -((b.val:ℤ)+K)) at h
  have hj' : (j.val:ℤ) = i + (a.val:ℤ) + K := by dsimp [j]; omega
  rwa [show (j.val:ℤ) + -((a.val:ℤ)+K) = i by omega,
      show (j.val:ℤ) + -((b.val:ℤ)+K) = i + ((a.val:ℤ)-b.val) by omega] at h

theorem uniform_sep {m : ℕ} (x : Fin m → Tape)
    (h : ∀ a, ∃ k, Marker (x a) k)
    (hin : Function.Injective (fun a => orb (x a))) :
    ∃ K : ℕ, ∀ a b : Fin m, ∀ t : ℤ, Match (x a) (x b) K t →
      Match (x b) (x a) K (-t) → a = b ∧ t = 0 := by
  have hs : ∀ p : Fin m × Fin m, ∃ k : ℕ, ∀ t : ℤ,
      Match (x p.1) (x p.2) k t → Match (x p.2) (x p.1) k (-t) →
        p.1 = p.2 ∧ t = 0 := by
    rintro ⟨a,b⟩
    obtain ⟨k,hk⟩ := h a
    by_cases e : a = b
    · subst b
      exact ⟨k,fun t ht _ => ⟨rfl,hk t ht⟩⟩
    · obtain ⟨l,hl⟩ := exclude_other (y := x b) hk (fun he => e (hin he : a = b))
      exact ⟨l,fun t ht hu => (hl t ht hu).elim⟩
  choose k hk using hs
  obtain ⟨K,hK⟩ := (Set.finite_range k).bddAbove
  refine ⟨K,?_⟩
  intro a b t ht hu
  have hb : k (a,b) ≤ K := hK ⟨(a,b),rfl⟩
  exact hk (a,b) t (match_mono ht hb) (match_mono hu hb)

theorem count_bound {X : Space} {b m : ℕ} (hw : Weak X b) (hi : Inv X)
    (x : Fin m → Tape) (hx : ∀ a, x a ∈ X) (h : ∀ a, ∃ k, Marker (x a) k)
    (hin : Function.Injective (fun a => orb (x a))) : m ≤ b := by
  obtain ⟨K,hK⟩ := uniform_sep x h hin
  obtain ⟨n,hn,F,hF,hmem⟩ := hw (m*(2*K)+1)
  let f : Fin m × Fin (n-2*K) → ↥F := fun p =>
    ⟨block n (shift (-((p.2.val:ℤ)+K)) (x p.1)),hmem _ (hi (hx p.1) _)⟩
  have hf : Function.Injective f := by
    rintro ⟨a,i⟩ ⟨b,j⟩ he
    have hh : block n (shift (-((i.val:ℤ)+K)) (x a)) =
        block n (shift (-((j.val:ℤ)+K)) (x b)) := congrArg Subtype.val he
    have hb := overlap hh.symm
    rw [show (j.val:ℤ)-i.val = -((i.val:ℤ)-j.val) by omega] at hb
    obtain ⟨e,te⟩ := hK a b _ (overlap hh) hb
    exact Prod.ext e (Fin.ext (by omega : i.val = j.val))
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe] at hcard
  rw [Nat.mul_sub_left_distrib] at hcard
  by_contra! hm
  have he := Nat.mul_le_mul_right n hm
  rw [Nat.succ_mul] at he
  omega

theorem long_bound {X : Space} (hc : IsClosed X) (hi : Inv X) (h : X.Countable)
    {b m : ℕ} (hw : Weak X b) (f : Fin m ↪ ↥(longOrbits X)) : m ≤ b := by
  have hr : ∀ a, ∃ x ∈ X, orb x = (f a).val := fun a => (f a).property.1
  choose x hx hxe using hr
  have hf : Function.Injective (fun a => orb (x a)) := by
    intro a b he
    apply f.injective
    exact Subtype.ext ((hxe a).symm.trans (he.trans (hxe b)))
  refine count_bound hw hi x hx (fun a => marker_exists hc hi h (hx a) ?_) hf
  rw [hxe a]
  exact (f a).property.2

theorem finite_long {X : Space} (hc : IsClosed X) (hi : Inv X) (h : X.Countable)
    {b : ℕ} (hw : Weak X b) : (longOrbits X).Finite := by
  by_contra hh
  have h' : (longOrbits X).Infinite := hh
  let f := Set.Infinite.natEmbedding _ h'
  let g : Fin (b+1) ↪ ↥(longOrbits X) :=
    ⟨fun i => f i.val, fun _ _ he => Fin.ext (f.injective he)⟩
  exact (Nat.not_succ_le_self b) (long_bound hc hi h hw g)

end OrbitPeel

#print axioms OrbitPeel.overlap
#print axioms OrbitPeel.uniform_sep
#print axioms OrbitPeel.count_bound
#print axioms OrbitPeel.long_bound
#print axioms OrbitPeel.finite_long
