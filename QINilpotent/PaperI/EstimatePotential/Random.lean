module

public import QINilpotent.PaperI.EstimatePotential.Extend
public import QINilpotent.PaperI.AreaWeak.Order

/-! An order bound in the Hilbert lattice yields random scalar functionals.
Each identity is taken first on a countable dense subsystem. The final
identity holds almost surely for each prescribed test. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap

namespace Potential
open Mark

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [ContinuousSMul ℝ E] [IsTopologicalAddGroup E] [FirstCountableTopology E]
    {S : Set E} {p : E → ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem random (d : Dense S) (ct : S.Countable) (cp : Continuous p) (p0 : p 0 = 0)
    (F : E →ₗ[ℝ] Hilbert μ) {B : Hilbert μ} (h : ∀ x, |F x| ≤ p x • B) :
    ∃ w : Ω → E →L[ℝ] ℝ, (∀ x, ∀ᵐ ω ∂μ, w ω x = F x ω) ∧
      ∀ᵐ ω ∂μ, ∀ x, |w ω x| ≤ p x * B ω := by
  classical
  have b (x : E) : ∀ᵐ ω ∂μ, |F x ω| ≤ p x * B ω := by
    filter_upwards [Areas.abs_le_ae (h x),Lp.coeFn_smul (p x) B] with ω hb he
    rwa [he,Pi.smul_apply,smul_eq_mul] at hb
  have sub (x y : E) : ∀ᵐ ω ∂μ, |F x ω - F y ω| ≤ p (x-y) * B ω := by
    have hh := b (x-y)
    rw [map_sub] at hh
    filter_upwards [hh,Lp.coeFn_sub (F x) (F y)] with ω hb he
    rwa [he,Pi.sub_apply] at hb
  have add (x y z : E) : ∀ᵐ ω ∂μ, |F x ω + F y ω - F z ω| ≤ p (x+y-z) * B ω := by
    have hh := sub (x+y) z
    rw [map_add] at hh
    filter_upwards [hh,Lp.coeFn_add (F x) (F y)] with ω hb he
    rwa [he,Pi.add_apply] at hb
  have h₁ : ∀ᵐ ω ∂μ, ∀ x ∈ S, |F x ω| ≤ p x * B ω :=
    (ae_ball_iff ct).mpr fun x _ => b x
  have h₂ : ∀ᵐ ω ∂μ, ∀ x ∈ S, ∀ y ∈ S, |F x ω - F y ω| ≤ p (x-y) * B ω :=
    (ae_ball_iff ct).mpr fun x _ => (ae_ball_iff ct).mpr fun y _ => sub x y
  have h₃ : ∀ᵐ ω ∂μ, ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, |F x ω + F y ω - F z ω| ≤ p (x+y-z) * B ω :=
    (ae_ball_iff ct).mpr fun x _ => (ae_ball_iff ct).mpr fun y _ =>
      (ae_ball_iff ct).mpr fun z _ => add x y z
  let W := fun (ω : Ω) (T : E →L[ℝ] ℝ) =>
    (∀ x ∈ S, T x = F x ω) ∧ ∀ x, |T x| ≤ p x * B ω
  have good : ∀ᵐ ω ∂μ, ∃ T, W ω T := by
    filter_upwards [h₁,h₂,h₃] with ω hb hs ha
    exact extend d (cp.mul_const (B ω)) (by simp [p0]) (fun x => F x ω) hb hs ha
  let w := fun ω => if hw : ∃ T, W ω T then hw.choose else 0
  have hw : ∀ᵐ ω ∂μ, W ω (w ω) := by
    filter_upwards [good] with ω ho
    dsimp only [w]
    rw [dite_eq_left ho]
    exact ho.choose_spec
  refine ⟨w,fun x => ?_,hw.mono fun _ h => h.2⟩
  obtain ⟨s,hs,lim⟩ := mem_closure_iff_seq_limit.mp (d x)
  have ss : ∀ᵐ ω ∂μ, ∀ n, |F (s n) ω - F x ω| ≤ p (s n-x) * B ω :=
    ae_all_iff.mpr fun n => sub (s n) x
  filter_upwards [hw,ss] with ω ho hh
  have he := le_of_tendsto_of_tendsto
    ((((w ω).continuous.tendsto x).comp lim).sub_const (F x ω)).abs
    (((cp.tendsto _).comp (lim.sub_const x)).mul_const (B ω))
    (Eventually.of_forall fun j => by
      change |w ω (s j) - F x ω| ≤ p (s j-x) * B ω
      rw [ho.1 _ (hs j)]
      exact hh j)
  rwa [sub_self,p0,zero_mul,abs_nonpos_iff,sub_eq_zero] at he

end Potential

end QINilpotent.PaperI.Estimates
