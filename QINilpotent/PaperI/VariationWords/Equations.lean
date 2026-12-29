module

public import QINilpotent.PaperI.VariationWords.Differential

/-! The equations of the first variation hold along every appended line, with no derivative required of the horizontal error itself. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Variation
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable {U : Substitution H} {l : Ultrafilter ℕ} {B : V →ₗ[ℝ] V} {u : G → V}
namespace Motion
variable [IsIsometricSMul G G] {m : Motion U l B u}
    {Y : List V → V →L[ℝ] L} {Z : List V → L} (h : m.Reads Y Z)
include h

theorem Reads.deriv (w : List V) (v : V) (s : ℝ) :
    HasDerivAt (fun t : ℝ => Y ((t • v) :: w)) (-cross H.tensor (B v) (val H u w v s)) s ∧
    HasDerivAt (fun t : ℝ => Z ((t • v) :: w)) (-Y ((s • v) :: w) (B v)) s := by
  let S := Icc (s-1) (s+1)
  have short : ∀ᶠ t in 𝓝 s, Short S s t := by
    filter_upwards [Icc_mem_nhds (show s-1 < s by linarith) (show s < s+1 by linarith)]
      with t ht
    exact ⟨⟨by linarith,by linarith⟩,ht,by
      rw [Real.dist_eq,abs_le]; constructor <;> linarith [ht.1,ht.2]⟩
  obtain ⟨C,D,p⟩ := m.pieces w v (show IsCompact S from isCompact_Icc) (convex_Icc _ _)
  have q (t : ℝ) (st : Short S s t) := p st
  constructor
  · apply quadratic (C := C) s 0
    filter_upwards [short] with t st
    obtain ⟨b,c,hb,hc,e₂,_⟩ := q t st
    refine ⟨b,?_,e₂⟩
    have g := m.passing (h _).1 (h _).2 hb hc
    simpa only [smul_zero,add_zero,smul_neg,map_smul,smul_apply] using
      tendsto_nhds_unique (h _).1 g.1
  · apply quadratic (C := D) s ((1/2:ℝ) • cross H.tensor (B v) (val H u w v s) (B v))
    filter_upwards [short] with t st
    obtain ⟨b,c,hb,hc,_,e₃⟩ := q t st
    refine ⟨c,?_,e₃⟩
    have g := m.passing (h _).1 (h _).2 hb hc
    rw [tendsto_nhds_unique (h _).2 g.2]
    simp only [map_smul,smul_apply,smul_neg]
    module

theorem Reads.zero (w : List V) (v : V) :
    Y (((0:ℝ) • v) :: w) = Y w ∧ Z (((0:ℝ) • v) :: w) = Z w := by
  have g := h (((0:ℝ) • v) :: w)
  simp only [middle,top,m.relative_zero] at g
  exact ⟨tendsto_nhds_unique g.1 (h w).1,tendsto_nhds_unique g.2 (h w).2⟩

end Motion

end QINilpotent.PaperI.Geometry.Variation
