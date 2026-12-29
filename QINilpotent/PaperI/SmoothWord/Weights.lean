module

public import QINilpotent.PaperI.SmoothWord.Bump

/-! Smooth coefficients giving the same physical direction at every radius. -/
@[expose] public section
namespace QINilpotent.PaperI.Window
open Module Set
open Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff

universe u
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {c : ℕ} (C : CentralFiltration e c)

namespace Frame.Kernel
variable {n : ℕ} {F : Frame e n} (K : F.Kernel)

noncomputable def weights (x : L) (z : Params n) : Params n :=
  K.φ z • (F.mat z).inverse (F.project (fun t => t • x))

noncomputable def b (x : L) (i : Fin n) (z : Params n) : ℝ := K.weights x z i

theorem vanish (x : L) {z : Params n} (hz : z ∉ tsupport K.φ) : K.weights x =ᶠ[𝓝 z] 0 := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
  simp only [weights,hy,Pi.zero_apply,zero_smul]

include C in
theorem weights_smooth (x : L) : ContDiff ℝ ∞ (K.weights x) := by
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  by_cases hz : z ∈ tsupport K.φ
  · have inv := (K.regular z hz).contDiffAt_map_inverse.comp z (F.mat_smooth C).contDiffAt
    exact K.smooth.contDiffAt.smul (inv.clm_apply contDiffAt_const)
  · exact contDiffAt_const.congr_of_eventuallyEq (K.vanish x hz)

include C in
theorem b_smooth (x : L) (i : Fin n) : ContDiff ℝ ∞ (K.b x i) :=
  contDiff_pi.mp (K.weights_smooth C x) i

theorem b_off (x : L) (i : Fin n) {z : Params n} (hz : z ∉ tsupport K.φ) :
    K.b x i =ᶠ[𝓝 z] 0 := by
  filter_upwards [K.vanish x hz] with y hy
  exact congrFun hy i

theorem equation (x : L) (z : Params n) (r : ℝ) :
    ∑ i, K.b x i z • F.column i z r = K.φ z • (r • x) := by
  change ∑ i, K.weights x z i • F.column i z r = _
  rw [← F.recover_mat,weights,map_smul,map_smul]
  by_cases hz : z ∈ tsupport K.φ
  · have h (u : Params n) : F.mat z ((F.mat z).inverse u) = u :=
      DFunLike.congr_fun (K.regular z hz).self_comp_inverse u
    rw [h]
    exact congrArg (K.φ z • ·) (F.expand _ (Axis.base x) r)
  · rw [show K.φ z = 0 from (notMem_tsupport_iff_eventuallyEq.mp hz).eq_of_nhds,
      zero_smul,zero_smul]

end Frame.Kernel

end QINilpotent.PaperI.Window
