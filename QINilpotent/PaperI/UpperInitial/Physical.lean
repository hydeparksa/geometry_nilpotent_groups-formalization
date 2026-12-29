module

public import QINilpotent.PaperI.UpperTrial.Theorem
public import QINilpotent.PaperI.UpperTwo.Isotropic

/-! The physical infima are computed before assigning lengths. The visible bounds are inherited from the whole, passive and common-kernel subgroups. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace

variable {ι κ Λ : Type} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {τ : U →ₗ[ℝ] Dual ℝ U} [Fintype ι] [DecidableEq ι] {A : Diagonal T ι}
variable {P : Plan A τ κ Λ} {γ δ t b c : ℝ}
variable {G L : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} 
    {X : Axis ι κ Λ → L} {w : Dual ℝ U → G → ℝ≥0∞ → ℝ}

noncomputable def price (e : ExpChart G L) (X : Axis ι κ Λ → L)
    (w : Dual ℝ U → G → ℝ≥0∞ → ℝ) (l : Dual ℝ U) (j : Axis ι κ Λ) :=
  Loops.threshold (RayPower e (w l) (X j))

open Loops
variable {J : Subgroup G} {D : Submodule ℝ U → Subgroup G}
    (raw : ∀ l j, RayPower e (w l) (X j) 1)
    (rate : HiddenPowers A J (D T.first) (D T.common) w)
    (full : ∀ j s l, 0 ≤ s → PowerOn J (w l) s → RayPower e (w l) (X j) s)
    (over : ∀ B j, P.mark j ∈ B → ∀ s l, 0 ≤ s → PowerOn (D B) (w l) s →
      RayPower e (w l) (X j) s)
    (gain : ∀ z ∈ T.first, price e X w (τ.flip z) .clock ≤ γ ∧
      ∀ j, price e X w (τ.flip z) (.upper j) ≤ γ)
    (cross : ∀ i j, price e X w (τ.flip (P.big i)) (.lower j) ≤ γ)

include raw rate full over gain cross in
theorem initial_of_powers : Initial P (price e X w) γ := by
  obtain ⟨t,t₀,t₁,ordinary⟩ := rate.regular
  obtain ⟨s,s₀,s₁,passive⟩ := rate.passive
  have hidden (i j) (hj : P.mark j ∈ T.common) :
      price e X w (A.x i) j ≤ 1/4 ∧ price e X w (A.p i) j ≤ 1/2 :=
    ⟨Height.le (by norm_num) (over T.common j hj _ _ (by norm_num) (rate.hidden i).1),
     Height.le (by norm_num) (over T.common j hj _ _ (by norm_num) (rate.hidden i).2)⟩
  refine ⟨fun l j => ⟨(ray_height zero_le_one (raw l j)).nonneg,Height.le zero_le_one (raw l j)⟩,
    fun i j => (Height.le t₀ (full _ _ _ t₀ (ordinary i))).trans_lt t₁,fun i => ?_,
    fun heat i => (hidden i .clock (P.heat heat).1).1,
    fun i j => hidden i (.upper j) (P.upper_mem j).1,fun i j => hidden i (.lower j) (P.lower_mem j),
    gain,cross⟩
  exact ⟨(Height.le s₀ (over T.first .clock P.time _ _ s₀ (passive i))).trans_lt s₁,
    Height.bound (by norm_num) fun b hb => over T.first .clock P.time _ _ (by linarith)
      (rate.measured i b hb)⟩

end QINilpotent.PaperI.Upper
