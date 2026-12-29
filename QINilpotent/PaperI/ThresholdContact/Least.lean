module

public import QINilpotent.PaperI.ThresholdContact.Marked
public import QINilpotent.PaperI.CentredGauge.Realisation

/-! A proper attained ideal would have a horizontal annihilator. The first gauge identity turns such a row into an actual primitive. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold
namespace Contact
open Cuts Mark Examples.Heis Scaling
open scoped RealInnerProductSpace ENNReal Pointwise

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Cocycle μ H e} {S : Action H (Hilbert μ)}
    {θ : V →ₗ[ℝ] Values V (Hilbert μ)} (h : F.Marked e S θ)

theorem full {N : Submodule ℝ V} (ideal : e.ideal N)
    (ann : ∀ l : Dual ℝ Plane, (∀ v ∈ N, l (O.p v) = 0) → l = 0) : N = ⊤ := by
  have he : N.map O.p = ⊤ := by
    apply Submodule.dualAnnihilator_eq_bot_iff.mp
    refine eq_bot_iff.mpr fun l hl => (Submodule.mem_bot _).mpr (ann _ fun v hv => ?_)
    exact (Submodule.mem_dualAnnihilator _).mp hl _ ⟨v,hv,rfl⟩
  have surj (v : Plane) : ∃ u ∈ N, u.1 = v := by
    have hh : v ∈ N.map O.p := he.symm ▸ (Submodule.mem_top : v ∈ (⊤ : Submodule ℝ Plane))
    exact hh
  obtain ⟨y,hy,ey⟩ := surj (0,1)
  have hz : Z ∈ N := by
    have ht := ideal X hy
    rwa [Examples.Heis.bracket,ey,show area X.1 (0,1) = 1 by simp [X,area],one_smul] at ht
  refine top_unique fun v _ => ?_
  obtain ⟨w,hw,ew⟩ := surj v.1
  have eq : v = w + (v.2-w.2) • Z := by
    ext <;> simp [Z,ew]
  exact eq.symm ▸ N.add_mem hw (N.smul_mem _ hz)

variable (bad : Different S θ)
include h bad

theorem attained_top {N : Submodule ℝ V} (ideal : e.ideal N)
    (hn : F.Attained e S N) : N = ⊤ := by
  let _ := ExpChart.lieRing C.smooth
  let _ := ExpChart.lieAlgebra C.smooth
  obtain ⟨D,rfl,hd⟩ := h.realising C C ideal hn
  refine full ideal fun l kill => ?_
  let f := l.comp O.p
  have hg (a : V) : D.transformed O a l = 0 := by
    change fluct (D.ψ a) f = 0
    apply Lp.ext
    filter_upwards [fluct_real (D.ψ a) f,hd.attained a,Lp.coeFn_zero ℝ 2 μ] with ω eq hω z
    rw [eq,z]
    exact kill _ hω
  refine no_first bad (u := (-1:ℝ) • D.b f) fun a => ?_
  have he := (congrArg (fun q : Values Plane (Hilbert μ) => q l) (D.first O h.stationary a)).symm.trans
    (hg a)
  change D.original O a l + D.d a f = 0 at he
  change S.HasD e a _ (D.original O a l)
  rw [eq_neg_of_add_eq_zero_left he]
  simpa only [neg_one_smul] using (D.log_deriv a f).smul (-1)

theorem least : F.Least e S ⊤ :=
  ⟨fun _ _ _ => Submodule.mem_top,h.top,fun _ hN hn => (attained_top h bad hN hn).ge⟩

end Contact

end Threshold

end QINilpotent.PaperI
