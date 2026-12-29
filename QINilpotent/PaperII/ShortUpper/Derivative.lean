module

public import QINilpotent.PaperII.ShortUpper.Series
public import QINilpotent.PaperII.ShortProbes.Rows
public import QINilpotent.PaperII.ShortLeaves.Contact

/-! The relative Cauchy–Riemann derivative lowers the weight of an upper monomial. The coefficients may depend on the horizontal readings and the graph parameter. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Stratified Admissible Flow Variation MatrixGroup Orbit RowCriterion
open Complex
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] {J : Subgroup (V ≃ₗ[ℝ] V)}
    {T : Submodule ℝ (V →L[ℝ] V)} {d : Loss.System J T W}
    {G L : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {i : d.row 0 →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] [LocallyCompactSpace G] [IsIsometricSMul G G]
    {N M : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {e' : ExpChart N M} {j : V →ₗ[ℝ] M} {D' : Dilations N} {c' : ℕ}
    {Q : Stratified e' D' j c'} [LocallyCompactSpace N] [IsIsometricSMul N N]
    (P : Projected d H Q μ)
    {σ : ℂ →L[ℝ] d.row 0} {x y : G}
namespace Projected

noncomputable def features (x : G) : V × d.Parameters := (P.g x, P.u x)

theorem relative_letter (A : PrincipalPlane d e i σ) (v : d.row 0) (l : ℕ) (u : M →ₗ[ℝ] ℂ) :
    Expansion Q P.w P.features μ l (fun x => relativeD H P.F (letter Q P.w l u) x v) := by
  refine (Velocity.contact (Q := Q) (w := P.w) (a := P.features) (μ := μ) (j v.val)
    (fun z => j (d.graph z.2 v.val - v.val)) l u).congr ?_
  filter_upwards [P.upper,P.relative,P.sheet.regular,P.full A.single,
    Admissible.chain H μ P.w_local (u.comp (Q.layer l)).toContinuousLinearMap.differentiable]
    with x h b t r s
  rw [ContinuousLinearMap.fderiv] at s
  symm
  change diff e i ((u.comp (Q.layer l)).toContinuousLinearMap ∘ P.w) x (back H P.F x v) = _
  rw [s,LinearMap.comp_apply,h,b r,block_back H P.F_lip (t.mp r)]
  rfl

theorem twist_letter (A : PrincipalPlane d e i σ) (l : ℕ) (u : M →ₗ[ℝ] ℂ) :
    Expansion Q P.w P.features μ l (twist H P.F σ (letter Q P.w l u)) :=
  (P.relative_letter A (σ I) l u).sub ((P.relative_letter A (σ 1) l u).scale I)

omit [BorelSpace G] [IsHaarMeasure μ] [SecondCountableTopology G] in
theorem letter_lip (l : ℕ) (u : M →ₗ[ℝ] ℂ) : LocallyLipschitz (letter Q P.w l u) :=
  (u.comp (Q.layer l)).toContinuousLinearMap.lipschitzWith.locallyLipschitz.comp P.w_local

omit [BorelSpace G] [IsHaarMeasure μ] [SecondCountableTopology G] in
theorem upper_lip {n : ℕ} {f : G → ℂ} (h : Upper Q P.w n f) : LocallyLipschitz f := by
  induction h with
  | one => exact (LipschitzWith.const 1).locallyLipschitz
  | cons l u _ ih => exact lip_mul (P.letter_lip l u) ih

theorem twist_upper (A : PrincipalPlane d e i σ) {n : ℕ} {f : G → ℂ} (h : Upper Q P.w n f) :
    twist H P.F σ f =ᵐ[μ] 0 ∨ ∃ m < n, Expansion Q P.w P.features μ m (twist H P.F σ f) := by
  induction h with
  | one => exact .inl (.of_forall (twist_const _ _ _ _))
  | @cons n f l u h ih =>
    refine .inr ⟨l+n,by omega,?_⟩
    have q := twist_mul H μ P.F σ (P.letter_lip l u) (P.upper_lip h)
    have t := (P.twist_letter A l u).mul (Expansion.of_upper h)
    rcases ih with a | ⟨m,s,p⟩
    · refine t.congr ?_
      filter_upwards [q,a] with x k z
      rw [k,z,Pi.zero_apply,mul_zero,add_zero]
    · exact (t.add (((Expansion.of_upper (Upper.single Q P.w l u)).mul p).mono (by omega))).congr (q.mono fun _ eq => eq.symm)

end Projected

end QINilpotent.PaperII.Short
