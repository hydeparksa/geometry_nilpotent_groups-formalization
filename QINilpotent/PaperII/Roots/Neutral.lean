module

public import QINilpotent.PaperII.Roots.Adjoint

/-! The neutral space is the direct sum of the maximal symmetric
space and its skew centraliser. -/
@[expose] public section
namespace QINilpotent.PaperII.Roots
open Module Filter Topology Set Metric Variation Adapted MatrixGroup
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}

noncomputable def skewCentraliser (G : Subgroup (V ≃ₗ[ℝ] V)) (T : Submodule ℝ (V →L[ℝ] V)) :=
  rootSpace G T 0 ⊓ alg (K G)

theorem mem_neutral : X ∈ rootSpace G T 0 ↔ X ∈ alg G ∧ ∀ H ∈ T, br X H = 0 := by
  constructor
  · intro h
    refine ⟨h.1,fun H hH => ?_⟩
    rw [br_skew]
    simpa only [LinearMap.zero_apply,zero_smul,neg_zero] using
      congrArg Neg.neg (h.2 ⟨H,hH⟩)
  · rintro ⟨h,c⟩
    refine ⟨h,fun H => ?_⟩
    rw [br_skew,c _ H.property,neg_zero,LinearMap.zero_apply,zero_smul]

theorem Torus.neutral (t : Torus G T) : T ≤ rootSpace G T 0 :=
  fun _ x => mem_neutral.mpr ⟨t.le x,fun _ y => t.comm x y⟩

theorem Torus.of_neutral (t : Torus G T) (x : X ∈ rootSpace G T 0) (s : X† = X) : X ∈ T :=
  t.maximal x.1 s (mem_neutral.mp x).2

theorem Torus.neutral_sum (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G) :
    T ⊔ skewCentraliser G T = rootSpace G T 0 := by
  refine le_antisymm (sup_le t.neutral inf_le_left) ?_
  intro X x
  have y := t.adj_root hg p x
  rw [neg_zero] at y
  let H := (2 : ℝ)⁻¹ • (X + X†)
  have h : H ∈ rootSpace G T 0 := Submodule.smul_mem _ _ (Submodule.add_mem _ x y)
  have s : H† = H := by
    unfold H
    rw [adj_smul,map_add,ContinuousLinearMap.adjoint_adjoint,add_comm]
  have e : H + H = X + X† := by
    rw [← two_smul ℝ]
    exact smul_inv_smul₀ two_ne_zero _
  have m := (rootSpace G T 0).sub_mem x h
  refine Submodule.mem_sup.mpr ⟨H,t.of_neutral h s,X-H,⟨m,hg.skew_iff.mpr ⟨m.1,?_⟩⟩,
    add_sub_cancel _ _⟩
  rw [map_sub,s,neg_sub,sub_eq_sub_iff_add_eq_add,add_comm _ X,e]

theorem Torus.neutral_disjoint (t : Torus G T) (hg : ClosedGroup G) :
    Disjoint T (skewCentraliser G T) := by
  apply Submodule.disjoint_def.mpr
  intro X x h
  have e := (hg.skew_iff.mp h.2).2
  rw [t.sym x,eq_neg_iff_add_eq_zero,← two_smul ℝ] at e
  exact (smul_eq_zero.mp e).resolve_left two_ne_zero

end QINilpotent.PaperII.Roots
