module

public import QINilpotent.PaperII.ShortSlice.Weights

/-! At positive total value the weight of the coefficient is strictly positive on every positive multiple of the simple coroot. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul RankOne

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {ρ : Rep M W} {f : Alt U W k} {z : W}


namespace Parameters
variable (d : Parameters M D α U)

variable {I J : Type*} [Fintype I] [Fintype J] {m : J → V →L[ℝ] V}
    {b : OrthonormalBasis I ℝ U} {r : I → ℕ} {l : ℕ}

variable [FiniteDimensional ℝ U]

theorem bright (a : Axes M T m) (b : OrthonormalBasis I ℝ U)
    (h : ∀ i, 0 < r i ∧ b i ∈ d.band (r i)) (p : 0 < ν (coroot α))
    (hf : f ∈ d.space ρ ν k) :
    Exterior.Bright b (fun i => (ρ.d (sharp T (r i • α)).val).toLinearMap)
      (fun j => d.ad (m j)) (fun j => (ρ.d (m j)).toLinearMap) f := by
  constructor
  · intro i v nz
    let l := ∑ j, r (v j)
    have m : f (b ∘ v) ∈ weight (ρ.axis T) (ν + l • α) :=
      hf.1 (r ∘ v) _ (fun j => (h _).2)
    have pos : 0 < (ν + l • α) (coroot α) := by
      rw [LinearMap.add_apply,LinearMap.smul_apply,coroot_value d.ne,
        ← Nat.cast_smul_eq_nsmul ℝ,smul_eq_mul]
      positivity
    have e : (sharp T (r i • α)).val = (r i : ℝ) • factor α • (coroot α).val := by
      rw [scaled_coroot d.ne,← Nat.cast_smul_eq_nsmul ℝ,map_smul,Submodule.coe_smul_of_tower]
    change 0 < ⟪ρ.d _ (f (b ∘ v)),f (b ∘ v)⟫
    rw [e,map_smul,map_smul,smul_apply,smul_apply,mem_weight_rep.mp m (coroot α),
      real_inner_smul_left,real_inner_smul_left,real_inner_smul_left]
    exact mul_pos (by exact_mod_cast (h i).1) (mul_pos (factor_pos d.ne)
      (mul_pos pos (real_inner_self_pos.mpr nz)))
  intro l v
  exact d.infinitesimal (a.mem l) hf.2 v

end Parameters

end QINilpotent.PaperII.Short
