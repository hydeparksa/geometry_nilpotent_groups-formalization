module

public import QINilpotent.PaperI.EstimateHeat.Iterate

/-! Pointwise heat inversion after testing by a right derivative.
The constants and moment estimates enter separately. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap

namespace Heat
open Operator
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c)
    (A : GradedScale e)
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsAddHaarMeasure ν]
    {q : ℝ} (hq : 1 < q) {d : ℕ}
    {u : 𝓢(L, ℝ) →L[ℝ] ℝ} {Z : ℕ → 𝓢(L, ℝ) →L[ℝ] ℝ}
    {n : ℕ} {f g h : 𝓢(L, ℝ)} {a k : ℝ} {B : ℕ → ℝ}

theorem scalar (D : Dilations G) (hd : 0 < d)
    (step : HeatStep C A ν hq d u (Z n) f g h)
    (mass : (∫ x, h x ∂ν) = 1) (hk : 0 < k) (ha : 0 ≤ a)
    (scale : ∀ j : ℕ, ∀ ψ, Z n (A.push (pow_pos (zero_lt_one.trans hq) j) ψ) =
      a^j * Z (n+j) ψ)
    (small : ∀ t, |Z n (sweep C A ν false t g f)| ≤ k * B n)
    (large : ∀ j t, |Z j (sweep C A ν true t f g)| ≤ k * B j)
    (s : Summable (fun j => (q^d * a)^j * |B (n+j)|))
    (endlim : Tendsto (fun j : ℕ => u (convS C ν f
      (A.push (pow_pos (zero_lt_one.trans hq) j) h))) atTop (𝓝 0)) :
    |u f| ≤ k * charge ((q^d)⁻¹) (q^d * a) B n := by
  have hp := zero_lt_one.trans hq
  have le : 1 < q^d := one_lt_pow₀ hq hd.ne'
  have ss := summable_geometric_of_lt_one (by positivity : 0 ≤ (q^d)⁻¹)
    (inv_lt_one_of_one_lt₀ le)
  apply combine ((u.continuous.tendsto f).comp (conv_zero C A ν D hq f h mass)) endlim _
    (initial C A ν hq step D hk small) (terminal C A ν hq step hk ha scale large) ss s
  exact congrArg (fun T : 𝓢(L, ℝ) →L[ℝ] 𝓢(L, ℝ) => u (convS C ν f (T h)))
    (push_congr (A := A) (inv_pos.mpr (pow_pos hp 0)) (pow_pos hp 0) (by simp))

theorem Octave.step (D : Dilations G)
    {κ ι : Type*} {X : ι → L} {Y : κ → L} {P : Operator κ}
    (O : Octave A ν (onS C Y P) hq) (hom : HomogeneousS A d (onS C Y P))
    (u : 𝓢(L, ℝ) →L[ℝ] ℝ) (l : List ι) (f : 𝓢(L, ℝ)) :
    HeatStep C A ν hq d (u.comp (rightW C X l))
      ((u.comp (onS C Y P)).comp (rightW C X l)) f O.primitive O.kernel := by
  intro r hr
  simp only [ContinuousLinearMap.comp_apply,rightW_conv C ν D]
  rw [← map_sub,Octave.convolution C O hom hr,map_smul,smul_eq_mul]

end Heat

end QINilpotent.PaperI.Estimates
