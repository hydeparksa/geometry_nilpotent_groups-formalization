module

public import QINilpotent.PaperI.VelocityPolynomial.Variation

/-! Rebasing along a conjugated flow gives a relative displacement. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
variable [IsTopologicalGroup H] {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
variable [IsProbabilityMeasure μ]
namespace Cocycle
variable {F : Cocycle μ G d} (v : F.Velocity e θ)
variable (r : F.Acts S) (strong : S.Strong)
variable [IsTopologicalGroup G]

omit [FiniteDimensional ℝ M] [IsProbabilityMeasure μ] [IsTopologicalGroup H] in
theorem rebased (F : Cocycle μ G d) (e : ExpChart G L) (g : G) (a : L) (t : ℝ) :
    (fun ω => d.relative (F.b (e.exp (t • e.Ad g a)) ω) (F.b (g * e.exp (t • a)) ω)) =ᵐ[μ]
      fun ω => F.b g (F.shift (e.exp (t • e.Ad g a)) ω) := by
  have he := (F.reduce (e.exp (t • e.Ad g a)) g).symm
  have hh : e.exp (t • e.Ad g a) * g = g * e.exp (t • a) := by
    rw [← map_smul (e.Ad g),e.exp_Ad,inv_mul_cancel_right]
  simpa only [hh,ExpChart.relative,ExpChart.product,d.neg] using he

include Q v

theorem Velocity.rebased (g : G) (b : L) :
    Rate μ (fun t ω => F.b g (F.shift (e.exp (t • e.Ad g b)) ω)) (F.b g)
      (fun ω => rep (θ b) (F.shift g ω) - rep (θ (e.Ad g b)) ω + F.residual e θ b g ω) := by
  have he := ((v (e.Ad g b)).pair (v.translated Q b g)).chain
    (u := fun ω => rep (θ b) (F.shift g ω) - rep (θ (e.Ad g b)) ω + F.residual e θ b g ω)
    (relative_poly Q) (Eventually.of_forall fun ω =>
      relative_rate D.smooth (F.b g ω) (rep (θ (e.Ad g b)) ω) (rep (θ b) (F.shift g ω)))
  apply he.congr (F.rebased e g b) _ (ae_eq_refl _)
  exact Eventually.of_forall fun _ => by simp [ExpChart.relative,d.zero]

end Cocycle

end QINilpotent.PaperI.Scaling
