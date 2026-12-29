module

public import QINilpotent.PaperII.Carnot.Scaling
public import QINilpotent.PaperII.Shared.QuotientMetric

/-! A group quotient by a closed dilation-invariant normal subgroup
inherits a left-invariant homogeneous metric. -/
@[expose] public section
namespace QINilpotent.PaperII

variable {G : Type*} [Group G] [MetricSpace G] [IsIsometricSMul G G]
    (S : Subgroup G) [S.Normal]

theorem cosetDist_left (a b d : G ⧸ S) :
    cosetDist S (a*b) (a*d) = cosetDist S b d := by
  unfold cosetDist
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left]

theorem cosetDist_scale (A : G ≃* G) (h : S.map (A : G →* G) = S)
    {r : ℝ} (hr : 0 < r) (scale : ∀ x y, dist (A x) (A y) = r * dist x y) (a b : G ⧸ S) :
    cosetDist S (QuotientGroup.congr S S A h a) (QuotientGroup.congr S S A h b) =
      r * cosetDist S a b := by
  let B := QuotientGroup.congr S S A h
  obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective b
  rw [QuotientGroup.congr_mk]
  apply le_antisymm
  · rw [← div_le_iff₀' hr]
    apply (le_cosetDist S a y _).mpr
    intro x hx
    rw [div_le_iff₀' hr,← scale,← hx,QuotientGroup.congr_mk]
    exact cosetDist_le S _ _
  · apply (le_cosetDist S _ (A y) _).mpr
    intro x hx
    obtain ⟨u,rfl⟩ := A.surjective x
    have hu : (u : G ⧸ S) = a := B.injective (by
      change QuotientGroup.congr S S A h u = _
      rw [QuotientGroup.congr_mk]
      exact hx)
    rw [scale,← hu]
    exact mul_le_mul_of_nonneg_left (cosetDist_le S _ _) hr.le

variable [hc : IsClosed (S : Set G)]

@[instance_reducible] noncomputable def homogeneousQuotient : MetricSpace (G ⧸ S) :=
  quotientMetric S hc

attribute [local instance] homogeneousQuotient

theorem isometric_quotient : IsIsometricSMul (G ⧸ S) (G ⧸ S) :=
  ⟨fun a => Isometry.of_dist_eq (cosetDist_left S a)⟩

namespace invariant
variable {S} {D : Dilations G} (h : invariant D S)

noncomputable def descend : Dilations (G ⧸ S) where
  δ r := if hr : 0 < r then QuotientGroup.congr S S (D.δ r) (h r hr) else MulEquiv.refl _
  scale := by
    intro r hr a b
    rw [dite_eq_left hr]
    exact cosetDist_scale S (D.δ r) (h r hr) hr (D.scale hr) a b

theorem descend_apply {r : ℝ} (hr : 0 < r) (x : G) :
    h.descend.δ r x = (D.δ r x : G ⧸ S) := by
  simp only [descend,dite_eq_left hr]
  rfl

end invariant
end QINilpotent.PaperII
