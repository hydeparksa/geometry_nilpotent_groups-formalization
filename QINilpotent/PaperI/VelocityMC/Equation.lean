module

public import QINilpotent.PaperI.VelocityMC.First

/-! Differentiating the tested identity gives the weak Maurer–Cartan equation. -/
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
variable [IsTopologicalGroup G] [FiniteDimensional ℝ L] (law : smoothLaw e)
variable {u : Hilbert μ} (hu : S.Smooth e u)

include law strong r v Q

theorem Velocity.remainder_derivative (l : Dual ℝ M) (a b : L)
    {x : Hilbert μ} (hx : ⇑x =ᵐ[μ] fun ω => l (d.ad (rep (θ a) ω) (rep (θ b) ω))) :
    HasDerivAt (fun t : ℝ => v.remainder Q l b (e.exp (t • a))) x 0 :=
  ((v.variation Q r strong law a b).linear l).origin (fun _ => v.remainder_ae _ _ _ _) hx

include hu in
theorem Velocity.equation (l : Dual ℝ M) (a b : L)
    {x : Hilbert μ} (hx : ⇑x =ᵐ[μ] fun ω => l (d.ad (rep (θ a) ω) (rep (θ b) ω))) :
    ⟪θ a l,S.D e b u⟫ - ⟪θ b l,S.D e a u⟫ = ⟪θ (e.ad a b) l - x,u⟫ := by
  have hd : HasDerivAt (fun t : ℝ => ⟪v.remainder Q l b (e.exp (t • a)),u⟫) ⟪x,u⟫ 0 := by
    simpa only [inner_zero_right,zero_add] using
      (v.remainder_derivative Q r strong law l a b hx).inner ℝ (hasDerivAt_const (0:ℝ) u)
  have he := (((v.row_test (S := S) law l a b u).fun_add (inverse_test law hu a (θ b l))).fun_sub
    (moving_test law θ l a b u)).fun_add hd
  simp only [v.test Q r law hu l b] at he
  have eq := he.unique (hasDerivAt_const _ _)
  rw [inner_sub_left]
  linarith

end Cocycle

end QINilpotent.PaperI.Scaling
