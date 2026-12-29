module

public import QINilpotent.PaperI.VariationWords.Passing

/-! Induction on words gives simultaneous pointwise limits without any uniform Lipschitz bound on their lifts. -/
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
variable (m : Motion U l B u) [IsIsometricSMul G G]

def Reads (Y : List V → V →L[ℝ] L) (Z : List V → L) : Prop :=
  ∀ w, Tendsto (fun n => m.middle n w) (l : Filter ℕ) (𝓝 (Y w)) ∧
       Tendsto (fun n => m.top n w) (l : Filter ℕ) (𝓝 (Z w))

omit [IsIsometricSMul G G] in
theorem empty :
    Tendsto (fun n => m.middle n []) (l : Filter ℕ) (𝓝 0) ∧
    Tendsto (fun n => m.top n []) (l : Filter ℕ) (𝓝 0) := by
  simp only [middle,top,relative,model,wordPoint,travel,map_one,inv_one,mul_one,
    second,third,unit_w,unit_z,smul_zero]
  exact ⟨tendsto_const_nhds,tendsto_const_nhds⟩

theorem limits : ∃ Y Z, m.Reads Y Z := by
  have one (w : List V) : ∃ y z,
      Tendsto (fun n => m.middle n w) (l : Filter ℕ) (𝓝 y) ∧
      Tendsto (fun n => m.top n w) (l : Filter ℕ) (𝓝 z) := by
    induction w with
    | nil => exact ⟨_,_,m.empty⟩
    | cons v w ih =>
      obtain ⟨y,z,hy,hz⟩ := ih
      obtain ⟨_,_,p⟩ := m.pieces w v (isCompact_Icc (a := 0) (b := 1)) (convex_Icc 0 1)
      obtain ⟨b,c,hb,hc,_,_⟩ := p (s := 0) (t := 1)
        ⟨left_mem_Icc.mpr zero_le_one,right_mem_Icc.mpr zero_le_one,by norm_num⟩
      have g := m.passing (Y := y) (Z := z)
        (by simpa only [middle,m.relative_zero] using hy)
        (by simpa only [top,m.relative_zero] using hz) hb hc
      simp only [one_smul] at g
      exact ⟨_,_,g⟩
  choose Y Z h using one
  exact ⟨Y,Z,h⟩

end Motion

end QINilpotent.PaperI.Geometry.Variation
