module

public import QINilpotent.PaperII.Moments.First

/-! Recover the parameter from the first moment by differentiation
on the coincidence set. The polynomial identity then holds everywhere. -/
@[expose] public section
namespace QINilpotent.PaperII.Moments
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible
open QINilpotent.PaperII.Fibres ChartPolynomial FiniteType
open Projected

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {x : G} {s U W : Set G} {a b f : G → ℝ} {Y : G → V}
    {k l : ℝ≥0} {p : ℕ → G → ℝ}
variable {d : Data H μ F s U W} {p q : G → ℝ} {a₀ : ℝ}
variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup Z] [Module ℝ Z]
    {X : Z →ₗ[ℝ] V →ₗ[ℝ] E} {u : G → Z} {R : G → V →ₗ[ℝ] E} {g : G → E}

structure Branch (H : Stratified e D i c) (X : Z →ₗ[ℝ] V →ₗ[ℝ] E)
    (R : G → V →ₗ[ℝ] E) where
  P : G → E
  Q : G → Z
  value : IsPoly e P
  parameter : IsPoly e Q
  identity : ∀ y, Admissible.diff e i P y = X (Q y) + R y

theorem Equation.derivative (h : Equation H μ F s X R g u) {P : G → E} (k : IsPoly e P) :
    ∀ᵐ x ∂μ, x ∈ s → g x = P (F x) →
      Admissible.diff e i P (F x) = X (u x) + R (F x) := by
  filter_upwards [diff_agree H μ h.lip ((k.local H).comp h.law.lip),h.identity,
    H.ae_pansu μ h.law.lip,h.nonsingular] with x a b p z
  intro m r
  apply (LinearMap.cancel_right (H.block_bijective h.law.lip z).2).mp
  rw [← b m,a r,diff_pansu H h.law.lip p k.smooth,diff_smooth (stratifiedLaw H) i k.smooth]
  rfl

theorem Equation.branch (h : Equation H μ F s X R g u) (j : Function.Injective X)
    (n : NoRankOne X) (b : Window F U W) (t : Positive μ F s U W) :
    ∃ B : Branch H X R, ∀ᵐ x ∂μ, x ∈ s → Fits F U W x →
      g x = B.P (F x) ∧ u x = B.Q (F x) := by
  obtain ⟨P,k,a⟩ := h.value n b t
  obtain ⟨L,l⟩ := X.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr j)
  let Q := fun y => L (Admissible.diff e i P y - R y)
  have q : IsPoly e Q := ((k.diff H).sub h.poly).map L
  have eq : ∀ᵐ x ∂μ, x ∈ s → Fits F U W x →
      g x = P (F x) ∧ u x = Q (F x) ∧
        Admissible.diff e i P (F x) = X (Q (F x)) + R (F x) := by
    filter_upwards [h.derivative k,a] with x d e
    intro m f
    have r := d m (e m f)
    have z : u x = Q (F x) := by
      dsimp only [Q]
      rw [r,add_sub_cancel_right]
      exact (DFunLike.congr_fun l (u x)).symm
    exact ⟨e m f,z,by rw [← z]; exact r⟩
  have f := (show ∃ᵐ x ∂μ, x ∈ s ∧ Fits F U W x from t).and_eventually eq
  have y := h.nonsingular.unique H h.law.lip (k.diff H) ((q.map X).add h.poly)
    (f.mono fun _ z => (z.2 z.1.1 z.1.2).2.2)
  exact ⟨⟨P,Q,k,q,congrFun y⟩,eq.mono fun _ w m a =>
    ⟨(w m a).1,(w m a).2.1⟩⟩

end QINilpotent.PaperII.Moments
