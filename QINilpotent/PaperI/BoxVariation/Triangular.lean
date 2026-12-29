module

public import QINilpotent.PaperI.BoxVariation.Ratio

/-! The limit is invariant in every higher output along a lower weight generator, in particular in weight one along half-weight directions. -/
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
variable (Q : Set G) {κ σ d C K R : ℝ} {m n j : ℕ}
variable {f M U Q}
variable {z : ∀ n : ℕ, Record f M U Q κ σ C n} {l : Ultrafilter ℕ} {u : G → V}
namespace Record.Limits
variable (h : Record.Limits z l u)
include h

variable [IsIsometricSMul G G] (hl : (l : Filter ℕ) ≤ atTop)
include hl

theorem higher {r s : ℚ} (hs : σ ≤ (s:ℝ) - (r:ℝ)) (x : G) {v : V} (hv : v ∈ f.layer r) :
    piece f s (u (x * H.horizontal.lift v) - u x) = 0 := by
  have hrs : r < s := Rat.cast_lt (K := ℝ) |>.mp
    (sub_pos.mp ((z 0).hs.trans_le hs))
  obtain ⟨F,_,_,hF⟩ := M.ordinary_limit D (l := l)
    (r := fun n => side (z n).r (z n).t r) (fun n => (z n).ω) (fun n => (z n).shift x)
    (Eventually.of_forall fun n => mul_pos (z n).range.rpos (Real.rpow_pos_of_pos (z n).tpos _))
  have p := (piece f s).continuous_of_finiteDimensional
  have h₁ := (p.tendsto _).comp ((h (x * H.horizontal.lift v)).sub (h x))
  have h₂ := (p.tendsto _).comp (((clean f).continuous_of_finiteDimensional.tendsto _).comp
    (hF (H.horizontal.lift v)))
  have lim := ((ratio_small z hs).mono_left hl).smul h₂
  rw [zero_smul] at lim
  exact tendsto_nhds_unique_of_eventuallyEq h₁ lim
    (Eventually.of_forall fun n => (z n).off_diagonal x hv hrs)

theorem half (hs : σ ≤ 1/2) (x : G) {v : V} (hv : v ∈ f.layer (1/2)) :
    piece f 1 (u (x * H.horizontal.lift v)) = piece f 1 (u x) := by
  have g := h.higher hl (s := 1) (r := 1/2) (by norm_num; linarith) x hv
  rwa [map_sub,sub_eq_zero] at g

end Record.Limits

end QINilpotent.PaperI.Geometry
