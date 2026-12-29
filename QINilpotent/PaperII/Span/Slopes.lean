module

public import QINilpotent.PaperII.Span.Single

/-! Normalise each difference from the original winner
by its loss there. Equal lengths exclude coincident normalised
differences. This is the only general position issue for a
two-way tie. -/
@[expose] public section
namespace QINilpotent.PaperII.Span
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Retract
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {E F W : Submodule ℝ V} {H Z : T} {S R : Set (T →ₗ[ℝ] ℝ)} {r s : ℝ}

noncomputable def slope (D : T) (μ ν : T →ₗ[ℝ] ℝ) :=
  (μ D - ν D)⁻¹ • (ν - μ)

omit [FiniteDimensional ℝ V] in
theorem slope_apply (D H : T) (μ ν : T →ₗ[ℝ] ℝ) :
    slope D μ ν H = (ν H - μ H) / (μ D - ν D) := by
  rw [slope,LinearMap.smul_apply,smul_eq_mul,LinearMap.sub_apply,div_eq_inv_mul]

theorem Family.orthogonal_slope (f : Family G D μ S) (m : ν ∈ S) :
    slope D μ ν (sharp T ν + sharp T μ) = 0 := by
  rw [slope_apply,map_add,map_add,f.equal_length m f.first,sharp_symm μ ν,add_comm,sub_self,zero_div]

theorem Family.slope_inj (f : Family G D μ S) : Set.InjOn (slope D μ) (S \ {μ}) := by
  intro α a β b eq
  have p := f.orthogonal_slope a.1
  have q := f.orthogonal_slope b.1
  rw [← eq] at q
  have z : slope D μ α (sharp T (α-β)) = 0 := by
    rw [map_sub,← add_sub_add_right_eq_sub _ _ (sharp T μ),map_sub,p,q,sub_self]
  have z' : slope D μ β (sharp T (α-β)) = 0 := eq ▸ z
  have e (ν) (m : ν ∈ S \ {μ}) (h : slope D μ ν (sharp T (α-β)) = 0) :
      ν (sharp T (α-β)) = μ (sharp T (α-β)) := by
    rw [slope_apply,div_eq_zero_iff] at h
    exact sub_eq_zero.mp (h.resolve_right (sub_pos.mpr (f.wins m.1 m.2)).ne')
  by_contra n
  have r := sharp_pos (sub_ne_zero.mpr n)
  rw [LinearMap.sub_apply,e α a z,e β b z',sub_self] at r
  exact lt_irrefl _ r

omit [FiniteDimensional ℝ V] in
theorem slope_le (h : ν D < μ D) :
    slope D μ ν H ≤ r ↔ ν (H + r • D) ≤ μ (H + r • D) := by
  rw [slope_apply,div_le_iff₀ (sub_pos.mpr h),map_add,map_add,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul]
  constructor <;> intro <;> linarith

omit [FiniteDimensional ℝ V] in
theorem slope_eq (h : ν D < μ D) :
    slope D μ ν H = r ↔ ν (H + r • D) = μ (H + r • D) := by
  rw [slope_apply,div_eq_iff (sub_pos.mpr h).ne',map_add,map_add,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul]
  constructor <;> intro <;> linarith

end QINilpotent.PaperII.Span
