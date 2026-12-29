module

public import QINilpotent.PaperII.Roots.Trace

/-! Identifying weights with vectors. The same duality on a general
subspace gives the orthogonal projection used for the centre. -/
@[expose] public section
namespace QINilpotent.PaperII.Roots
open Module Filter Topology Set Metric Variation Adapted MatrixGroup
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}

noncomputable def flat (T : Submodule ℝ (V →L[ℝ] V)) : T →ₗ[ℝ] T →ₗ[ℝ] ℝ :=
  (frob.compl₂ T.subtype).domRestrict T

theorem flat_injective (T : Submodule ℝ (V →L[ℝ] V)) : Function.Injective (flat T) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro X hx
  exact Subtype.ext (frob_zero (X := (X : V →L[ℝ] V)) (DFunLike.congr_fun hx X))

noncomputable def sharp (T : Submodule ℝ (V →L[ℝ] V)) : (T →ₗ[ℝ] ℝ) ≃ₗ[ℝ] T :=
  (LinearEquiv.ofBijective (flat T) ⟨flat_injective T,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [Module.finrank_linearMap,Module.finrank_self,mul_one])).mp (flat_injective T)⟩).symm

theorem sharp_flat (X : T) : sharp T (flat T X) = X :=
  (sharp T).apply_symm_apply X

theorem flat_sharp (f : T →ₗ[ℝ] ℝ) : flat T (sharp T f) = f :=
  (sharp T).symm_apply_apply f

theorem sharp_eq (f : T →ₗ[ℝ] ℝ) (Y : T) : frob (sharp T f).val Y.val = f Y :=
  DFunLike.congr_fun (flat_sharp f) Y

theorem sharp_symm (f g : T →ₗ[ℝ] ℝ) : f (sharp T g) = g (sharp T f) := by
  rw [← sharp_eq f,← sharp_eq g,frob_symm]

theorem sharp_pos {f : T →ₗ[ℝ] ℝ} (h : f ≠ 0) : 0 < f (sharp T f) := by
  rw [← sharp_eq]
  exact frob_pos (fun e => h ((sharp T).injective ((Subtype.ext e).trans (map_zero _).symm)))

theorem frob_projection (T : Submodule ℝ (V →L[ℝ] V)) (X : V →L[ℝ] V) :
    ∃ B ∈ T, ∀ Y ∈ T, frob (X-B) Y = 0 := by
  let f := (frob X).domRestrict T
  refine ⟨_,(sharp T f).property,fun Y hY => ?_⟩
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero]
  exact (sharp_eq f ⟨Y,hY⟩).symm

def Stable (T : Submodule ℝ (V →L[ℝ] V)) : Prop := ∀ ⦃X⦄, X ∈ T → X† ∈ T

theorem Stable.separate (t : Stable T) (h : X ∈ T) (o : ∀ Y ∈ T, tr (X*Y) = 0) : X = 0 := by
  apply frob_zero
  rw [frob_eq,cyclic]
  exact o _ (t h)

theorem Stable.projection (t : Stable T) (X : V →L[ℝ] V) :
    ∃ B ∈ T, ∀ Y ∈ T, tr ((X-B)*Y) = 0 := by
  obtain ⟨B,hB,e⟩ := frob_projection T X
  refine ⟨B,hB,fun Y hY => ?_⟩
  rw [← tr_adj,adj_mul,cyclic]
  exact e _ (t hY)

theorem stable_alg (hg : ClosedGroup G) (p : PolarGroup G) : Stable (alg G) :=
  fun _ h => adj_alg hg p h

end QINilpotent.PaperII.Roots
