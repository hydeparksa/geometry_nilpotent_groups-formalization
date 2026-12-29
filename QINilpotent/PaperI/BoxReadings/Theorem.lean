module

public import QINilpotent.PaperI.BoxReadings.Raw

/-! All three tests survive projection and division by the crossing error. The strict exponent gap is used only here. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise
open Variation

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable {Z ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {τ : Triple V Z} (f : Flag.Frame τ ι)
variable {Ω : Type*}
variable (M : Family G V Ω) (U : Substitution H)
variable (Q : Set G) {κ σ d C K R : ℝ} {m n j : ℕ}
variable {f M U Q}
variable {ρ : ℝ}

variable [IsIsometricSMul G G]
namespace Record
variable {z : ∀ n : ℕ, Record f M U Q κ σ C n} {l : Ultrafilter ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : L →ₗ[ℝ] Z} {q : L →ₗ[ℝ] E} {α : ℝ}

theorem Raw.passes [Fintype ι] (h : Raw z q α) (hl : (l : Filter ℕ) ≤ atTop)
    (hp : Realises H τ p) (dom : Dominates H q p) (hα : κ * σ < α) : Passes z l p := by
  constructor
  · intro w v hw x
    obtain ⟨A,hA,b⟩ := stretch_norm f
    simp only [fun n => (z n).measure₂_eq hp]
    refine (dom.vanish (z := z) (K := A*‖x‖) hα
      (fun n => Submodule.sub_mem _ (Substitution.w_mem H _ _) (Substitution.w_mem H _ _))
      ?_).mono_left hl
    filter_upwards [h.middle hw] with n hn
    refine (hn _).trans ((mul_le_mul_of_nonneg_left
      (b (z n).r (z n).t (z n).range.rpos.le (z n).range.aspect x)
      (Real.rpow_nonneg (z n).range.rpos.le _)).trans_eq ?_)
    rw [← (z n).cost_middle]
    ring
  · intro w v hw
    simp only [fun n => (z n).measure₃_sub hp]
    refine (dom.vanish (z := z) (K := 1) hα
      (fun n => Submodule.sub_mem _ (Substitution.z_mem H _) (Substitution.z_mem H _))
      ?_).mono_left hl
    filter_upwards [h.top hw] with n hn
    rw [mul_one]
    exact hn.trans ((z n).cost_top _)
  · intro a b d x y u w hx hy hu gt hw
    simp only [fun n => (z n).measure₃_eq hp]
    refine (dom.vanish (z := z) (K := 1) hα (fun n => Substitution.z_mem H _) ?_).mono_left hl
    filter_upwards [h.above hx hy hu gt hw] with n hn
    rw [mul_one]
    exact hn.trans ((z n).cost_top _)

end Record

end QINilpotent.PaperI.Geometry
