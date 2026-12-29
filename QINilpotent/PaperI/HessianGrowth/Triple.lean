module

public import QINilpotent.PaperI.HessianGrowth.Product

/-! A derivative can be transferred to either of the other entries of the tensor. The shifted velocities vary in every finite moment. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {Ω G L U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {X Y : L} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {S : Action G (Hilbert μ)} {R : Potential S T} {A B : Coefficients Ω U}
variable {σ : DyadicLaw G} {a b d : ℝ} {f g : G → Ω → U}
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {z : G → Ω → V}
variable {F : G → Ω → U} {Z : G → Ω → V} [IsProbabilityMeasure μ]

theorem Differentiates.triple [FiniteDimensional ℝ U] {G₁ w W₁ : G → Ω → U}
    (h : Differentiates μ e X f F) (k : Differentiates μ e X g G₁)
    (j : Differentiates μ e X w W₁) (T : Triple U ℝ) :
    Differentiates μ e X (fun x ω => T.T (f x ω) (g x ω) (w x ω)) (fun x ω =>
      T.T (F x ω) (g x ω) (w x ω) + T.T (f x ω) (G₁ x ω) (w x ω) +
        T.T (f x ω) (g x ω) (W₁ x ω)) := by
  simpa only [LinearMap.id_apply,LinearMap.add_apply] using!
    (h.bilinear k T.T).bilinear j (LinearMap.id : Dual ℝ U →ₗ[ℝ] Dual ℝ U)

theorem Potential.shift_varies (R : Potential S T) {w : Ω → V}
    (hw : ∀ l : Dual ℝ V, PolyMoments μ (fun ω => l (w ω))) :
    Varies μ (fun g ω => w (R.P.shift g ω)) := by
  intro g l
  let y := asField (hw l).all
  have ha (x : G) : ⇑(S.T x y) =ᵐ[μ] fun ω => l (w (R.P.shift x ω)) :=
    (R.P.apply x _).trans ((R.P.mp x).quasiMeasurePreserving.ae_eq_comp (asField_ae _))
  have hy : All y := (hw l).all.congr (asField_ae _).symm
  have hh : Areas.Regular (fun x => S.T x y) :=
    .of_continuous (R.strong y) fun _ => ⟨fun p => size p y, Eventually.of_forall
      fun _ => ⟨R.P.all _ hy,fun p _ _ => (R.P.size_eq _ _ p).le⟩⟩
  exact (hh g).congr (Eventually.of_forall ha) (ha g)

theorem Equations.vary (h : Equations R e X A) :
    Varies μ (fun x ω => A.v (R.P.shift x ω)) :=
  R.shift_varies h.velocity

omit [IsProbabilityMeasure μ] in
theorem Equations.diff (h : Equations R e X A) :
    Differentiates μ e X R.f (fun x ω => A.v (R.P.shift x ω)) := h.df

end QINilpotent.PaperI.Powers
