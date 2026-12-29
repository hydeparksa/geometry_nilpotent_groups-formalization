module

public import QINilpotent.PaperI.BoxSymbol.Bound

/-! Use the limiting block as the identification of horizontal directions. This makes the contact equations those of the leading tensor itself. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII PaperII.Weak PaperII.FiniteType Filter Topology MeasureTheory Measure

variable {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {D : Dilations G} (P : Horizontal e D V)
    [FiniteDimensional ℝ V] (B : V ≃ₗ[ℝ] V)

noncomputable def targetFrame : Horizontal e D V where
  incl := P.incl.comp B.symm.toLinearMap
  p x := B (P.p x)
  proj v := by simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,P.proj,B.apply_symm_apply]
  add x y := by rw [P.add,map_add]
  cont := B.toLinearMap.continuous_of_finiteDimensional.comp P.cont
  dilate hr v := by
    simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,map_smul]
    simpa only [map_smul] using P.dilate hr (B.symm v)
  scale hr x := by rw [P.scale hr,map_smul]

theorem target_lift (v : V) :
    (targetFrame P B).lift v = P.lift (B.symm v) := rfl

end QINilpotent.PaperI.Geometry
