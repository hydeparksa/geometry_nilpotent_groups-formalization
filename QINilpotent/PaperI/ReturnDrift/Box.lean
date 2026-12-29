module

public import QINilpotent.PaperI.ReturnWindow.Endpoint

/-! Two-box defects and the restriction of a box estimate to an arbitrary signed physical segment. -/
@[expose] public section
namespace QINilpotent.PaperI.Returns
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure Estimates Transfer
open PaperII (Dilations Stratified OrthogonalAction)
open PaperII.OrthogonalAction (diff)
open Areas (Bound BoxCost sample sample_cont paired shifted shifted_cont atHeight atHeight_apply)
open scoped CompactlySupported

variable {G L V ι : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {σ : DyadicLaw G} {w : ι → L} {a : ι → ℝ}
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    {φ ψ : Kernel e} {m : ℕ}
variable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} {x y : Hilbert μ} {f : G → Hilbert μ}
    {s : ℝ} {α : ι → Hilbert μ}
variable {v : L} {t : ℝ} {u : ℕ → Hilbert μ}
variable {k R : ℝ} {F : ℕ → G → Hilbert μ}

noncomputable def defect (S : Action G (Hilbert μ)) (f : G → Hilbert μ) (g h : G) :=
  f (g*h) - f g - S.T g (f h)

def DefectCost (σ : DyadicLaw G) (S : Action G (Hilbert μ)) (f : G → Hilbert μ) (s : ℝ) :=
  BoxCost s (fun n (z : G × G) => defect S f (σ.act n z.1) (σ.act n z.2))

theorem defect_cont [IsTopologicalGroup G] (S : Action G (Hilbert μ))
    (hf : Continuous f) (g : G) : Continuous (defect S f g) :=
  ((hf.comp (continuous_const.mul continuous_id)).sub continuous_const).sub
    ((S.T g).continuous.comp hf)

theorem line_box (l : Letters σ e w a) (j : ι) (R : ℝ)
    (h : BoxCost k (fun n y => F n (σ.act n y))) :
    ∃ K : ℝ≥0∞ → ℝ, Allowance K ∧ ∀ n : ℕ, ∀ t : ℝ, |t| ≤ R * (2^n : ℝ)^a j →
      Bound (fun p => K p * (2^n : ℝ)^k) (F n (e.exp (t • w j))) := by
  let p (u : ℝ) := e.exp (u • w j)
  have hc : Continuous p := e.exp.continuous.comp (continuous_id.smul continuous_const)
  obtain ⟨K,hK,b⟩ := h _ ((isCompact_Icc (a := -R) (b := R)).image hc)
  refine ⟨K,hK,fun n t ht => ?_⟩
  have hp : 0 < (2^n : ℝ)^a j := by positivity
  have he : |t/(2^n : ℝ)^a j| ≤ R := by
    rw [abs_div,abs_of_pos hp]
    exact (div_le_iff₀ hp).mpr ht
  have z := b n _ (mem_image_of_mem p (abs_le.mp he))
  simpa only [p,l.exp,zpow_natCast,div_mul_cancel₀ _ hp.ne'] using z

theorem fixed_line (l : Letters σ e w a) (j : ι) (t : ℝ)
    (h : BoxCost k (fun n y => F n (σ.act n y))) :
    Paid .single k (fun n => F n (e.exp (t • w j))) := by
  obtain ⟨K,hK,b⟩ := line_box l j |t| h
  exact Paid.of_bounds hK fun n => b n t
    (le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow
      (one_le_pow₀ (by norm_num)) (l.positive j).le))

theorem shift_paid (σ : DyadicLaw G) (P : Spatial S) (h : Paid .single s u) :
    BoxCost s (fun n g => S.T (σ.act n g) (u n)) := by
  obtain ⟨K,hK,b⟩ := h.bounds
  exact fun _ _ => ⟨_,hK,fun n g _ =>
    ⟨P.all _ (b n).all,fun p hp ht => (P.size_eq _ _ p).le.trans ((b n).le _ hp ht)⟩⟩

end QINilpotent.PaperI.Returns
