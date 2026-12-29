module

public import QINilpotent.PaperI.ListInside.Parameter

/-! Adding a variable to an integral representation. The new coefficient
is the old coefficient for a second derivative, at a translated point. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure PaperII
open scoped CompactlySupported

open Estimates

variable {G : Type*} [Group G] [MetricSpace G]
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G} {φ : Kernel e}
variable {K : Set L} {A B : ℝ} {m : ℕ}
variable {ι : Type*} [FiniteDimensional ℝ L] {P : Parameter} {s : Finset ι}
    {v : Basis ι ℝ L} {E : Set L}

namespace Factors

omit [FiniteDimensional ℝ L] in
theorem fixed (f : Factors P L) (x : L) : Continuous (fun t => f.F t x) :=
  f.cont.comp (continuous_id.prodMk continuous_const)

omit [FiniteDimensional ℝ L] in
theorem integral_more (f : Factors P L) (l : L →L[ℝ] ℝ) (hB : 0 ≤ B)
    {w : L → P.T → ℝ} (hw : Continuous (Function.uncurry w)) (z v x : L) (hx : l x ∈ Icc (-B) B) :
    (∫ p : (P.more B).T, w (z + p.1.val • v) p.2 * (f.more l hB).F p x ∂(P.more B).κ) =
    ∫ t : Icc (-B) B, max (l x - t.val) 0 *
      (∫ p, w (z + t.val • v) p * f.F p x ∂P.κ) ∂segmentMeasure B := by
  let G := fun p : (Icc (-B) B × P.T) => w (z + p.1.val • v) p.2 * (f.more l hB).F p x
  have ct : Continuous G := by
    have c : Continuous (fun p : (Icc (-B) B × P.T) => (z + p.1.val • v,p.2)) := by fun_prop
    exact (hw.comp c).mul ((f.more l hB).fixed x)
  change (∫ p, G p ∂(segmentMeasure B).prod P.κ) = _
  rw [integral_prod G (ct.integrable_of_hasCompactSupport (.of_compactSpace _))]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  change w (z + t.val • v) p * (ramp l t x * f.F p x) = _
  rw [ramp_eq l t hx,mul_left_comm]

end Factors

noncomputable def axis (v : Basis ι ℝ L) (j : ι) := (v.coord j).toContinuousLinearMap

theorem axis_self (v : Basis ι ℝ L) (j : ι) : axis v j (v j) = 1 := by
  change v.coord j (v j) = _
  simp [Basis.coord_apply]

theorem axis_other {j k : ι} (h : j ≠ k) (v : Basis ι ℝ L) : axis v j (v k) = 0 := by
  classical
  change v.coord j (v k) = _
  simp [Basis.coord_apply,h]

noncomputable def portion (v : Basis ι ℝ L) (s : Finset ι) (x : L) : L :=
  ∑ j ∈ s, axis v j x • v j

theorem portion_zero {j : ι} (h : j ∉ s) (v : Basis ι ℝ L) (x : L) :
    axis v j (portion v s x) = 0 := by
  rw [portion,_root_.map_sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [map_smul,axis_other (ne_of_mem_of_not_mem hk h).symm,smul_zero]

theorem portion_all [Fintype ι] (v : Basis ι ℝ L) (x : L) : portion v Finset.univ x = x :=
  v.sum_repr x

omit [FiniteDimensional ℝ L] in
theorem axis_bound (l : L →L[ℝ] ℝ) (hK : IsCompact K) (hE : IsCompact E) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ x ∈ K, -B < l x) ∧ ∀ x ∈ E, l x ∈ Icc (-B) B := by
  obtain ⟨R,b⟩ := (hK.union hE).exists_bound_of_continuousOn l.continuous.continuousOn
  refine ⟨max R 0 + 1,by positivity,fun x hx => ?_,fun x hx => ?_⟩
  · have hb := (neg_le_abs (l x)).trans (b x (Or.inl hx))
    linarith [le_max_left R 0]
  have hb := abs_le.mp (b x (Or.inr hx))
  constructor <;> linarith [le_max_left R 0]

end QINilpotent.PaperI.Transfer
