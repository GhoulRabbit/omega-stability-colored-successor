import OrbitHits
/-! A derivative hit is an unbounded family of finite queries to the input language. -/
open Set Topology
namespace OrbitPeel

def lang (X : Space) (w : Word) : Prop := (cyl w ∩ X).Nonempty

def Witness (L : Word → Prop) (A : Space) {k : ℕ} (f : Fin k → Word) : Prop :=
  (∀ i, L (f i) ∧ cyl (f i) ⊆ A) ∧
  ∀ i j, i ≠ j → ∀ x, x ∈ cyl (f i) → x ∈ cyl (f j) → False

theorem witness_iff {A X : Space} (ho : IsOpen A) :
    (A ∩ X).Infinite ↔ ∀ k : ℕ, ∃ f : Fin k → Word, Witness (lang X) A f := by
  constructor
  · intro hh k
    let e := Set.Infinite.natEmbedding _ hh
    let x : Fin k → Tape := fun i => (e i.val).val
    have hx : ∀ i, x i ∈ A ∩ X := fun i => (e i.val).property
    have hin : Function.Injective x := fun _ _ h => Fin.ext (e.injective (Subtype.ext h))
    have hd : ∀ i j : Fin k, ∃ t : ℤ, i ≠ j → x i t ≠ x j t := by
      intro i j
      by_cases h : i = j
      · exact ⟨0,fun hn => (hn h).elim⟩
      obtain ⟨t,ht⟩ := Function.ne_iff.mp (fun he => h (hin he) : x i ≠ x j)
      exact ⟨t,fun _ => ht⟩
    choose t ht using hd
    let F := Finset.univ.image fun p : Fin k × Fin k => t p.1 p.2
    have hw : ∀ i, ∃ w, x i ∈ cyl w ∧ cyl w ⊆ A ∩ cyl (agrees F (x i)) := by
      intro i
      apply cyl_basis
      exact (ho.inter (cyl_clopen _).2).mem_nhds
        ⟨(hx i).1,agrees_iff.mpr (fun _ _ => rfl)⟩
    choose f hf hs using hw
    refine ⟨f,fun i => ⟨⟨x i,hf i,(hx i).2⟩,fun _ h => (hs i h).1⟩,?_⟩
    intro i j hne y hi hj
    have hm : t i j ∈ F := Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩
    apply ht i j hne
    exact (agrees_iff.mp (hs i hi).2 _ hm).symm.trans (agrees_iff.mp (hs j hj).2 _ hm)
  · intro hw hf
    let F := hf.toFinset
    obtain ⟨f,hf'⟩ := hw (F.card+1)
    have hx : ∀ i, ∃ x, x ∈ cyl (f i) ∧ x ∈ X := fun i => (hf'.1 i).1
    choose x h1 h2 using hx
    have hm : ∀ i, x i ∈ F := fun i => hf.mem_toFinset.mpr ⟨(hf'.1 i).2 (h1 i),h2 i⟩
    let g : Fin (F.card+1) → ↥F := fun i => ⟨x i,hm i⟩
    have hg : Function.Injective g := by
      intro i j he
      have h : x i = x j := congrArg Subtype.val he
      exact Classical.byContradiction fun hn => hf'.2 i j hn (x i) (h1 i) (h.symm ▸ h1 j)
    have e := Fintype.card_le_of_injective g hg
    rw [Fintype.card_fin,Fintype.card_coe] at e
    exact Nat.not_succ_le_self _ e

def Query (L : Word → Prop) (l : List Word) (w : Word) : Prop :=
  ∀ (I : Finset ℤ) (k : ℕ), ∃ f : Fin k → Word, Witness L (cut w l I) f

theorem query_iff {X : Space} {l : List Word} {w : Word} :
    Query (lang X) l w ↔ Hit X l w :=
  forall_congr' fun I => (witness_iff (cut_clopen w l I).2).symm

def Test (L : Word → Prop) (done : List Word) : List Word → Prop
  | [] => ¬ Query L done ∅
  | w::l => (∀ i, ¬ (Query L done (insert (i,false) w) ∧
        Query L done (insert (i,true) w))) ∧ Test L (w::done) l

theorem test_check (X : Space) (done l : List Word) :
    Test (lang X) done l ↔ Check X done l := by
  induction l generalizing done with
  | nil => rw [Test,Check,query_iff]
  | cons w l ih => simp only [Test,Check,UniqueWord,query_iff,ih]

end OrbitPeel

#print axioms OrbitPeel.witness_iff
#print axioms OrbitPeel.query_iff
#print axioms OrbitPeel.test_check
