module

public import QINilpotent.PaperII.LightFrame.Plane

/-! The two opposite spaces of skew matrices and the coroot in null coordinates. -/
@[expose] public section
namespace QINilpotent.PaperII.LightFrame
open Module Set LieAlgebra
open Matrix OrthogonalModel RankOne
open scoped RealInnerProductSpace

variable {I U : Type*} [DecidableEq I] [Fintype I] [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {s : Signs ℝ I} {t i j : I}
    {X Y : Matrix I I ℝ} {a b : I → ℝ} {u v w : U} {r : ℝ}
attribute [local instance 100] LieRing.ofAssociativeRing
namespace Plane
variable (p : Plane s t i U)

noncomputable def generator (a : I → ℝ) : U →ₗ[ℝ] Matrix I I ℝ where
  toFun u := s.wedge (p.E u) a
  map_add' u v := by rw [map_add,s.add_wedge]
  map_smul' t v := by rw [map_smul,s.smul_wedge]; rfl

noncomputable abbrev F := p.generator (ray t i (-1))
noncomputable abbrev R := p.generator (ray t i 1)

noncomputable def height (s : Signs ℝ I) (t i : I) := s.wedge (ray t i 1) (ray t i (-1))

theorem low (u : U) : p.F u ∈ s.skews := s.wedge_skew _ _
theorem high (u : U) : p.R u ∈ s.skews := s.wedge_skew _ _

theorem on_space (a : ℝ) (u v : U) :
    p.generator (ray t i a) u *ᵥ p.E v = ⟪u,v⟫ • ray t i a := by
  change s.wedge _ _ *ᵥ _ = _
  rw [s.wedge_apply,p.product,p.perp,zero_smul,sub_zero]

theorem F_top (u : U) : p.F u *ᵥ ray t i 1 = (2:ℝ) • p.E u := by
  change s.wedge _ _ *ᵥ _ = _
  rw [s.wedge_apply,p.perp',s.form_symm,p.cross,zero_smul,zero_sub,neg_smul,neg_neg]

theorem R_top (u : U) : p.R u *ᵥ ray t i 1 = 0 := by
  change s.wedge _ _ *ᵥ _ = _
  rw [s.wedge_apply,p.perp',p.null,zero_smul,zero_smul,sub_zero]

theorem F_bottom (u : U) : p.F u *ᵥ ray t i (-1) = 0 := by
  change s.wedge _ _ *ᵥ _ = _
  rw [s.wedge_apply,p.perp',p.bottom,zero_smul,zero_smul,sub_zero]

theorem R_bottom (u : U) : p.R u *ᵥ ray t i (-1) = (2:ℝ) • p.E u := by
  change s.wedge _ _ *ᵥ _ = _
  rw [s.wedge_apply,p.perp',p.cross,zero_smul,zero_sub,neg_smul,neg_neg]

include p

theorem ht_top : height s t i *ᵥ ray t i 1 = (2:ℝ) • ray t i 1 := by
  rw [height,s.wedge_apply,p.null,s.form_symm,p.cross,zero_smul,zero_sub,neg_smul,neg_neg]

theorem ht_bottom : height s t i *ᵥ ray t i (-1) = (-2:ℝ) • ray t i (-1) := by
  rw [height,s.wedge_apply,p.cross,p.bottom,zero_smul,sub_zero]

theorem ht_space (u : U) : height s t i *ᵥ p.E u = 0 := by
  rw [height,s.wedge_apply,p.perp,p.perp,zero_smul,zero_smul,sub_zero]

end Plane

end QINilpotent.PaperII.LightFrame
