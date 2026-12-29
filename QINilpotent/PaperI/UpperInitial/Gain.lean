module

public import QINilpotent.PaperI.UpperInitial.Physical

/-! Two applications of the power gain suffice for all the hidden readings. -/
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
open Loops
variable {J : Subgroup G} {D : Submodule ℝ U → Subgroup G}
    (raw : ∀ l j, RayPower e (w l) (X j) 1)
    (rate : HiddenPowers A J (D T.first) (D T.common) w)
    (full : ∀ j s l, 0 ≤ s → PowerOn J (w l) s → RayPower e (w l) (X j) s)
    (over : ∀ B j, P.mark j ∈ B → ∀ s l, 0 ≤ s → PowerOn (D B) (w l) s →
      RayPower e (w l) (X j) s)
    (g : ∀ B, ModGain (D B) w (remaining (D B) w))
    (eq : P.K = remaining (D T.first) w)
    (iso : Isotropic (fun B => remaining (D B) w) T τ)

include raw rate full over g eq iso in
theorem initial_of_isotropic : ∃ γ ∈ Ico (0:ℝ) 1, Initial P (price e X w) γ := by
  let B := T.first ⊓ orth τ P.K
  have inside : remaining (D B) w ≤ orth τ T.first := by
    unfold B
    rw [eq]
    exact iso.gain
  obtain ⟨r,r₀,r₁,H⟩ := g B
  obtain ⟨s,s₀,s₁,E⟩ := g T.first
  have bound (z : U) (hz : z ∈ T.first) (j : Axis ι κ Λ) (hj : P.mark j ∈ B) :
      price e X w (τ.flip z) j ≤ max r s := by
    have ann : τ.flip z ∈ (remaining (D B) w).dualAnnihilator :=
      (Submodule.mem_dualAnnihilator _).mpr fun x hx => mem_orth.mp (inside hx) z hz
    exact (Height.le r₀ (over B j hj _ _ r₀ (H _ ann))).trans (le_max_left _ _)
  refine ⟨max r s,⟨le_max_of_le_left r₀,max_lt r₁ s₁⟩,initial_of_powers raw rate full over
    (fun z hz => ⟨bound z hz .clock ⟨P.time,orth_mono P.hidden P.silent⟩,fun j =>
      bound z hz (.upper j) ⟨T.common_le_first (P.upper_mem j).1,(P.upper_mem j).2⟩⟩) ?_⟩
  intro i j
  have ann : τ.flip (P.big i) ∈ (remaining (D T.first) w).dualAnnihilator := by
    rw [← eq]
    refine (Submodule.mem_dualAnnihilator _).mpr fun x hx => ?_
    rw [LinearMap.flip_apply,P.skew,mem_orth.mp (P.upper_mem i).2 x hx,neg_zero]
  exact (Height.le s₀ (over T.first (.lower j) (T.common_le_first (P.lower_mem j))
    _ _ s₀ (E _ ann))).trans (le_max_right _ _)

end QINilpotent.PaperI.Upper
