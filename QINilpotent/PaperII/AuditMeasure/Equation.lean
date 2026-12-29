module

public import QINilpotent.PaperII.AuditMeasure.Law
public import QINilpotent.PaperII.Separation.Conclusion

/-! The signed moment and separation assertions on arbitrary Haar measurable
sets. The disjoint pieces can be taken Borel subsets of the original set. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible
open QINilpotent.PaperII.Fibres ChartPolynomial FiniteType
open Moments Separation

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {s t : Set G}
variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup Z] [Module ℝ Z]
    {X : Z →ₗ[ℝ] V →ₗ[ℝ] E} {u : G → Z} {R : G → V →ₗ[ℝ] E} {g : G → E}

structure SignedEquation (H : Stratified e D i c) (μ : Measure G) (F : G → G) (s : Set G)
    (X : Z →ₗ[ℝ] V →ₗ[ℝ] E) (R : G → V →ₗ[ℝ] E) (g : G → E) (u : G → Z) : Prop where
  law : AdmissibleSet H μ F s
  nonsingular : Nonsingular e D μ F
  lip : LocallyLipschitz g
  poly : IsPoly e R
  identity : ∀ᵐ x ∂μ, x ∈ s →
    Admissible.diff e i g x = (X (u x) + R (F x)).comp (H.pansuBlock F x)

omit [FiniteDimensional ℝ E] [SecondCountableTopology G] [IsIsometricSMul G G]
    [LocallyCompactSpace G] [BorelSpace G] [IsHaarMeasure μ] in
theorem SignedEquation.representative (a : SignedEquation H μ F s X R g u) :
    ∃ t ⊆ s, t =ᵐ[μ] s ∧ Equation H μ F t X R g u := by
  obtain ⟨t,h,m,z⟩ := a.law.representative
  exact ⟨t,h,m,z,a.nonsingular,a.lip,a.poly,a.identity.mono fun _ k j => k (h j)⟩

omit [FiniteDimensional ℝ E] [SecondCountableTopology G] [IsIsometricSMul G G]
    [LocallyCompactSpace G] [BorelSpace G] [IsHaarMeasure μ] in
theorem enlarge (m : t ⊆ s) (z : t =ᵐ[μ] s)
    (h : Splits H μ F t X R g u) : Splits H μ F s X R g u := by
  obtain ⟨B,p,c,d,q,v⟩ := h
  refine ⟨B,p,c,d,?_,fun b k => ⟨(v b k).1.trans m,(v b k).2⟩⟩
  filter_upwards [z,q] with x hx hq w
  exact hq (hx.mpr w)

theorem moments (a : SignedEquation H μ F s X R g u) (j : Function.Injective X)
    (n : NoRankOne X) :
    ∃ B : Set (Branch H X R), B.Countable ∧
      ∀ᵐ x ∂μ, x ∈ s → ∃ b ∈ B, g x = b.P (F x) ∧ u x = b.Q (F x) := by
  obtain ⟨_,_,z,t⟩ := a.representative
  obtain ⟨B,c,p⟩ := red_moment t j n
  refine ⟨B,c,?_⟩
  filter_upwards [z,p] with x hx hp w
  exact hp (hx.mpr w)

theorem separate {ι : Type*} [Nontrivial ι] {P : ι → Submodule ℝ V}
    {Q : ι → Submodule ℝ E} (k : Blocks X P Q) (a : SignedEquation H μ F s X R g u) :
    NoRankOne X ∧ Splits H μ F s X R g u := by
  obtain ⟨_,m,z,t⟩ := a.representative
  exact (red_separate k t).imp_right (enlarge m z)

end QINilpotent.PaperII.Audit
