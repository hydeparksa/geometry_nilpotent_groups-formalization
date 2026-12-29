module

public import QINilpotent.PaperI.HessianUnit.Rows

/-! Normalised observations of scalar fields as distributions on the group of letters. -/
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
variable {f g h : G → Ω → ℝ} [MeasurableSpace G] [BorelSpace G] (ν : Measure G)
    [IsFiniteMeasureOnCompacts ν] (σ : DyadicLaw G) {a b d : ℝ}

noncomputable def observe (e : ExpChart G L) (r : ℝ) (u : Varies μ f) : Family e μ :=
  atHeight r (paired ν (sample σ u.field) (sample_cont σ u.continuous))

theorem observe_apply (e : ExpChart G L) (r : ℝ) (u : Varies μ f) (n : ℕ) (φ : Kernel e) :
    observe ν σ e r u n φ = ((2^n:ℝ)^r)⁻¹ •
      ∫ x, φ.val x • u.field (σ.act n x) ∂ν := rfl

theorem observe_congr (e : ExpChart G L) (r : ℝ) (u : Varies μ f) (v : Varies μ g)
    (he : ∀ x, f x =ᵐ[μ] g x) : observe ν σ e r u = observe ν σ e r v := by
  ext1 n
  apply LinearMap.ext
  intro φ
  rw [observe_apply,observe_apply,u.congr_field v he]

theorem observe_add (e : ExpChart G L) (r : ℝ) (u : Varies μ f) (v : Varies μ g)
    (w : Varies μ h) (he : ∀ x, h x =ᵐ[μ] fun ω => f x ω + g x ω) :
    observe ν σ e r w = observe ν σ e r u + observe ν σ e r v := by
  have eq (x : G) : w.field x = u.field x + v.field x := by
    apply Lp.ext
    filter_upwards [w.ae x,he x,Lp.coeFn_add (u.field x) (v.field x),u.ae x,v.ae x]
      with ω a i b c d
    rw [a,i,b,Pi.add_apply,c,d]
  funext n
  apply LinearMap.ext
  intro φ
  simp only [observe_apply,Pi.add_apply,LinearMap.add_apply,eq,smul_add]
  erw [integral_add (pair_int ν _ (sample_cont σ u.continuous n) φ)
    (pair_int ν _ (sample_cont σ v.continuous n) φ),smul_add]
  rfl

end QINilpotent.PaperI.Powers
