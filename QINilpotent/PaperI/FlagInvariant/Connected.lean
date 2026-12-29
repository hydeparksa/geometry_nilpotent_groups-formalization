module

public import QINilpotent.PaperI.FlagInvariant.Pullback

/-! A finite orbit of subspaces is fixed on the identity component. Pointwise convergence suffices. -/
@[expose] public section
namespace QINilpotent.PaperI.Flag
open Module Set

variable {V Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {t : Triple V Z} {θ : ℝ}
variable [FiniteDimensional ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V]

def symmetries (t : Triple V Z) : Set (V → V) :=
  {u | ∃ g : V ≃ₗ[ℝ] V, Symmetry t g ∧ ⇑g = u}

theorem maps_closed (A B : Submodule ℝ V) :
    IsClosed {u : V → V | ∀ x ∈ A, u x ∈ B} := by
  simp only [ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    B.isClosed_of_finiteDimensional.preimage (continuous_apply x)

theorem Asymmetric.connected_level (d : Asymmetric t θ) {r : ℝ} (a : r ≤ 1)
    {C : Set (V → V)} (c : IsPreconnected C) (i : id ∈ C) (s : C ⊆ symmetries t)
    {g : V ≃ₗ[ℝ] V} (h : ⇑g ∈ C) :
    (d.b.level r a).comap g.toLinearMap = d.b.level r a := by
  classical
  let S := d.b.level r a
  let D := {K ∈ possible t | finrank ℝ K = finrank ℝ S ∧ K ≠ S}
  let U := fun K : Submodule ℝ V => {u : V → V | ∀ x ∈ K, u x ∈ S}
  have f : D.Finite := (finite_possible t).subset fun _ m => m.1
  have split : C ⊆ U S ∪ ⋃ K ∈ D, U K := by
    intro u m
    obtain ⟨k,b,rfl⟩ := s m
    by_cases q : S.comap k.toLinearMap = S
    · exact Or.inl (show S ≤ S.comap k.toLinearMap from q.ge)
    · exact Or.inr (mem_iUnion₂.mpr
        ⟨_,⟨d.pull_level b a,comap_rank S k,q⟩,le_refl (S.comap k.toLinearMap)⟩)
  by_contra v
  obtain ⟨k,b,e⟩ := s h
  have z : k = g := LinearEquiv.ext (congrFun e)
  subst k
  have right : (C ∩ ⋃ K ∈ D, U K).Nonempty :=
    ⟨g,h,mem_iUnion₂.mpr ⟨_,⟨d.pull_level b a,comap_rank S g,v⟩,
      le_refl (S.comap g.toLinearMap)⟩⟩
  obtain ⟨u,m,l,q⟩ := isPreconnected_closed_iff.mp c _ _ (maps_closed S S)
    (f.isClosed_biUnion (fun K _ => maps_closed K S)) split ⟨id,i,fun _ e => e⟩ right
  obtain ⟨j,_,rfl⟩ := s m
  have w : S = S.comap j.toLinearMap :=
    Submodule.eq_of_le_of_finrank_eq l (comap_rank S j).symm
  obtain ⟨K,p,hk⟩ := mem_iUnion₂.mp q
  exact p.2.2 ((Submodule.eq_of_le_of_finrank_eq
    (show K ≤ S.comap j.toLinearMap from hk) (p.2.1.trans (comap_rank S j).symm)).trans w.symm)

end QINilpotent.PaperI.Flag
