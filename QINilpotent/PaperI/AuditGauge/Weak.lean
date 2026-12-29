module

public import QINilpotent.PaperI.CutTwist.Generator

/-! The infinitesimal generator in a fixed direction, tested only on smooth vectors. Strong differentiability follows by integrating the translated weak identities. -/
@[expose] public section
namespace QINilpotent.PaperI.Cuts.Action
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} {a : L} {x y : E}

def WeakD (S : Action G E) (e : ExpChart G L) (a : L) (x y : E) :=
  ∀ v, S.Smooth e v → ⟪y,v⟫ = -⟪x,S.D e a v⟫

theorem HasD.weak (law : smoothLaw e) (h : S.HasD e a x y) : S.WeakD e a x y :=
  fun _ hv => h.skew (hv.hasD law a)

theorem WeakD.line (law : smoothLaw e) (h : S.WeakD e a x y)
    {v : E} (hv : S.Smooth e v) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ⟪S.T (e.exp (s • a)) x,v⟫) ⟪S.T (e.exp (t • a)) y,v⟫ t := by
  let g := e.exp (t • a)
  have ht := hv.shift law g⁻¹
  have hh := (hasDerivAt_const (0:ℝ) x).inner ℝ (ht.inverse law a)
  simp only [inner_zero_left,add_zero,inner_neg_right,← h _ ht] at hh
  rw [hasDerivAt_iff_tendsto_slope_zero] at hh ⊢
  simp only [zero_add,zero_smul,e.zero,inv_one,S.one,S.adj,inv_inv] at hh
  simpa only [g,e.line,S.mul] using hh

variable [IsTopologicalGroup G] [FiniteDimensional ℝ L] [CompleteSpace E]
    (strong : S.Strong) (law : smoothLaw e)
include strong law

theorem WeakD.toStrong (h : S.WeakD e a x y) : S.HasD e a x y := by
  have hc : Continuous fun s : ℝ => S.T (e.exp (s • a)) y :=
    (strong y).comp (e.exp.continuous.comp (continuous_id.smul continuous_const))
  have eq (t : ℝ) : S.T (e.exp (t • a)) x = (∫ s : ℝ in 0..t, S.T (e.exp (s • a)) y) + x := by
    apply sub_eq_iff_eq_add.mp
    apply separate strong law
    intro v hv
    let ℓ := innerSL ℝ v
    have d (s : ℝ) : HasDerivAt (fun r : ℝ => ⟪S.T (e.exp (r • a)) x,v⟫)
        (ℓ (S.T (e.exp (s • a)) y)) s := by
      change HasDerivAt _ ⟪v,S.T _ y⟫ _
      rw [real_inner_comm]
      exact h.line law hv s
    have u := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d s)
      ((ℓ.continuous.comp hc).intervalIntegrable 0 t)
    rw [ℓ.intervalIntegral_comp_comm (hc.intervalIntegrable _ _),zero_smul,e.zero,S.one] at u
    rw [inner_sub_left,real_inner_comm v (∫ s : ℝ in 0..t, S.T (e.exp (s • a)) y)]
    exact u.symm
  have hh := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (0:ℝ) 0)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  unfold HasD
  simp_rw [eq]
  simpa only [zero_smul,e.zero,S.one] using! hh.add_const x

theorem weak_iff : S.WeakD e a x y ↔ S.HasD e a x y :=
  ⟨fun h => h.toStrong strong law, fun h => h.weak law⟩

end QINilpotent.PaperI.Cuts.Action
