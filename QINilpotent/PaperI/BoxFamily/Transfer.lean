module

public import QINilpotent.PaperI.BoxFamily.Aspect

/-! Transfer the uniform estimate from the limit to the family. For fixed aspect ratio the threshold can absorb an arbitrarily small extra error. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable {Z ι : Type*} [AddCommGroup Z] [Module ℝ Z]
    {τ : Triple V Z} (f : Flag.Frame τ ι)
variable {Ω : Type*}
variable (M : Family G V Ω) {H} (U : Substitution H)
variable {l : Ultrafilter ℕ} {R r : ℕ → ℝ} {ω : ℕ → Ω} {b : ℕ → G}
    {F : G → V} [IsIsometricSMul G G]
variable {f M} {K d : ℝ} {Q : Set G} (hQ : IsCompact Q)
    (models : M.models f H K) (hk : 0 ≤ K) [Fintype ι] (gap : Gap f d)

include models hQ hk gap in
theorem Family.transfer :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → ∀ᶠ R : ℝ in atTop,
      ∀ ω b r, M.range R ω b r → ∃ A, IsBlock f A ∧ ∀ w ∈ Q,
        ‖M.box f U ω b r t w - A (H.horizontal.p w)‖ ≤ C * t^(-d) := by
  obtain ⟨C,hC,est⟩ := model_bound f H.horizontal hk gap H.generates M.K hQ
  refine ⟨C+1,by positivity,?_⟩
  intro t ht
  have hp := zero_lt_one.trans_le ht
  by_contra fail
  rw [eventually_atTop] at fail
  push Not at fail
  choose R hR ω b r range bad using fun n : ℕ => fail (n:ℝ)
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have large : Tendsto R (l : Filter ℕ) atTop :=
    (tendsto_atTop_mono hR tendsto_natCast_atTop_atTop).mono_left hl
  have hr : ∀ᶠ n in (l : Filter ℕ), 0 < r n :=
    (large.eventually (eventually_gt_atTop (0:ℝ))).mono fun n h => h.trans_le (range n).2.1
  obtain ⟨F,ho,hf,lim⟩ := M.ordinary_limit D ω b hr
  obtain ⟨A,m⟩ := models large (Eventually.of_forall range) lim
  choose w hw err using fun n => bad n (targetBlock f A) (target_block f A)
  have mem : ∀ᶠ n in (l : Filter ℕ), w n ∈ Q := Eventually.of_forall hw
  obtain ⟨x,hx,limx⟩ := hQ.ultrafilter_le_nhds' (l.map w) mem
  have tend : Tendsto w (l : Filter ℕ) (𝓝 x) := limx
  have p := (((targetBlock f A).continuous_of_finiteDimensional.comp H.horizontal.cont).tendsto x).comp tend
  have lower := ge_of_tendsto (((M.box_limit f U t hr lim tend).sub p).norm)
    (Eventually.of_forall fun n => (err n).le)
  exact (not_le.mpr (mul_lt_mul_of_pos_right (lt_add_one C) (by positivity : 0 < t^(-d))))
    (lower.trans (est m hf ho t ht _ (aspect_act f U t) x hx))

end QINilpotent.PaperI.Geometry
