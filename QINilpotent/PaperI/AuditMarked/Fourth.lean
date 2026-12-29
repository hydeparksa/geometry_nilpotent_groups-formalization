module

public import QINilpotent.PaperI.AuditMarked.Graded
public import QINilpotent.PaperI.AuditMarked.Quotient

/-! The ordinary layer maps survive the quotient by the fifth lower central term. -/
@[expose] public section
namespace QINilpotent.PaperI.Main
open LieModule Module

variable {L M : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing M] [LieAlgebra ℝ M]
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

theorem second_descends (p : M →ₗ[ℝ] V) (q : M →ₗ[ℝ] W)
    (ker : p.ker = (layer M 1).toSubmodule)
    (β : V →ₗ[ℝ] V →ₗ[ℝ] W) (br : ∀ x y, q ⁅x,y⁆ = β (p x) (p y)) :
    (layer M 2).toSubmodule ≤ q.ker := by
  rw [layer,lowerCentralSeries_succ,LieSubmodule.lieIdeal_oper_eq_linear_span',Submodule.span_le]
  rintro _ ⟨x,_,y,hy,rfl⟩
  have he : p y = 0 := LinearMap.mem_ker.mp (ker.symm ▸ (show y ∈ (layer M 1).toSubmodule from hy))
  rw [SetLike.mem_coe,LinearMap.mem_ker,br,he,map_zero]

theorem class_four (f : L ≃ₗ⁅ℝ⁆ M) (p : M →ₗ[ℝ] V) (q : M →ₗ[ℝ] W)
    (ker : p.ker = (layer M 1).toSubmodule)
    (β : V →ₗ[ℝ] V →ₗ[ℝ] W) (br : ∀ x y, q ⁅x,y⁆ = β (p x) (p y)) :
    ∃ (B : (L ⧸ layer L 4) ≃ₗ⁅ℝ⁆ (M ⧸ layer M 4))
      (π : (M ⧸ layer M 4) →ₗ[ℝ] V) (ρ : (M ⧸ layer M 4) →ₗ[ℝ] W),
      (∀ y, π (LieIdeal.mkQ (layer M 4) y) = p y) ∧
      (∀ y, ρ (LieIdeal.mkQ (layer M 4) y) = q y) ∧
      (∀ x, B (LieIdeal.mkQ (layer L 4) x) = LieIdeal.mkQ (layer M 4) (f x)) ∧
      (∀ x, π (B (LieIdeal.mkQ (layer L 4) x)) = p (f x)) ∧
      (∀ x, ρ (B (LieIdeal.mkQ (layer L 4) x)) = q (f x)) := by
  obtain ⟨B,h⟩ := lower_quotient f 4
  have a : (layer M 4).toSubmodule ≤ p.ker := by
    rw [ker]
    exact antitone_lowerCentralSeries ℝ M M (show 1 ≤ 4 by decide)
  have b : (layer M 4).toSubmodule ≤ q.ker := by
    exact le_trans (show (layer M 4).toSubmodule ≤ (layer M 2).toSubmodule from
      antitone_lowerCentralSeries ℝ M M (show 2 ≤ 4 by decide)) (second_descends p q ker β br)
  let π := (layer M 4).toSubmodule.liftQ p a
  let ρ := (layer M 4).toSubmodule.liftQ q b
  refine ⟨B,π,ρ,fun _ => rfl,fun _ => rfl,h,fun x => ?_,fun x => ?_⟩
  · rw [h]; rfl
  · rw [h]; rfl

end QINilpotent.PaperI.Main
