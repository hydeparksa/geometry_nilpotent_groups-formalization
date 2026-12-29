module

public import QINilpotent.PaperI.MarkAverage.Equations

/-! Paper I §2, le:gaugemark. Centred gauge changes preserve the second marking up to a null sequence. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {H N V Z : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {l : ExpChart N H} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z]
    [IsProbabilityMeasure μ]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {S : Action G (Hilbert μ)}
namespace Change
variable (D : Change e S l) (O : Ordinary l V Z) (hS : Stationary S)
variable {U W : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup W] [Module ℝ W] {R : Coeff e U}
    {π : U →ₗ[ℝ] V} {η : L →ₗ[ℝ] Values U (Hilbert μ)}
    (kill : ∀ a v, π (R.r a v) = 0)
    (link : ∀ a, push π (η a) = D.transformed O a)
    {P : ℕ → Space S} (hP : Common e P)
    {p : ℕ → Values U (Hilbert μ)} (hp : ∀ j f, R.rows.Solves (P j) η (p j) f)

include hS kill link hp

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ U] in
theorem plain_exists (j : ℕ) :
    Plain e (P j) (D.original O) (push π (p j) - cut (P j) (push O.p D.b)) :=
  ordinary_first (hp j) kill (d := (push O.p).comp D.d)
    (fun a f => D.log_deriv a (f.comp O.p))
    (fun a => (link a).trans (D.first O hS a))

include hP in
theorem le_gaugemark (β : U →ₗ[ℝ] U →ₗ[ℝ] W) (τ : W →ₗ[ℝ] Z)
    (br : ∀ v w, τ (β v w) = O.γ (π v) (π w))
    (hc : O.p (mean μ D.b) = 0)
    {z : ℕ → Values V (Hilbert μ)} (hz : ∀ j, Plain e (P j) (D.original O) (z j))
    (a : L) (m : Z →ₗ[ℝ] ℝ) :
    Tendsto (fun j => m (O.q (D.A a) + τ (K β (P j) (p j) η a)) -
      m (marking (D.B O) O.γ (z j) (D.original O) a)) atTop (𝓝 0) := by
  have cen : Centred S (push O.p D.b) := (hS.iff_centred _).mpr ((mean_push _ _).trans hc)
  exact compare β O.γ τ O.skew br kill (u := push O.p D.b) (d := (push O.p).comp D.d)
    (fun a f => D.log_deriv a (f.comp O.p))
    (fun a => (link a).trans (D.first O hS a)) hP hp hz
    (O.q.comp D.A) (D.B O) (D.second O hS hc) cen a m

end Change

end QINilpotent.PaperI.Mark
