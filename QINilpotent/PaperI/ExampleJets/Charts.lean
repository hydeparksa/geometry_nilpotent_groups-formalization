module

public import QINilpotent.PaperI.ExampleJets.Model
public import QINilpotent.PaperI.ExampleTiles.Global

/-! The translation formula for the phase in one strip. Only four bounded real parameters remain in a translated differential. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Contact
open Module Set Filter Topology
open scoped ContDiff
open Heis Paths Metric

namespace Recipe
variable (D : Recipe)
abbrev Parameters := ℝ × ℝ × Plane

noncomputable def domain : Set Parameters :=
  Icc (-D.time) D.time ×ˢ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) (2*Real.pi) ×ˢ Icc (0:ℝ) 1

theorem compact : IsCompact D.domain :=
  isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))

noncomputable def offset (s : Parameters) (h : Heis.H) : Plane :=
  let z := s.2.1
  let p := s.2.2
  (p.1 + (D.α*z*h.x + D.β*(z*z*h.z-p.2*z*h.x)),p.2+z*h.y)

noncomputable def prototype (s : Parameters) (h : Heis.H) : V →L[ℝ] V :=
  D.response s.1 s.2.1 (D.offset s h)

noncomputable def matrix (s : Parameters) (h : Heis.H) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ _ + s.1 • D.prototype s h

theorem models : Models D.domain D.prototype := by
  intro s hs h
  have ht := D.valid ((abs_le.mpr hs.1).trans D.time_le)
  let f : Parameters × V → ℝ × Plane := fun w => (w.1.1,D.offset w.1 (H.coord.symm w.2))
  have hf : ContDiffAt ℝ ∞ f (s,h) := by
    simp only [f,offset,H.coord,Equiv.coe_fn_symm_mk]
    fun_prop
  have hz (z : ℝ) : ContDiffAt ℝ ∞ (fun w => D.response (f w).1 z (f w).2) (s,h) :=
    by
      have u := ((D.response_packet z).smooth _ ht (f (s,h)).2).comp (s,h) hf
      exact u
  have hy : ContDiffAt ℝ ∞ (fun w : Parameters × V => w.1.2.1) (s,h) := by fun_prop
  have hi (s : Parameters) (v : V) :
      D.prototype s (H.coord.symm v) =
        (1-s.2.1) • D.response s.1 0 (D.offset s (H.coord.symm v)) +
          s.2.1 • D.response s.1 1 (D.offset s (H.coord.symm v)) := D.interpolate _ _ _
  simp only [hi]
  exact ((contDiffAt_const.sub hy).smul (hz 0)).add (hy.smul (hz 1))

theorem matrices : Models D.domain D.matrix := by
  intro s hs h
  exact contDiffAt_const.add (contDiffAt_fst.fst.smul (D.models s hs h))

end Recipe

namespace Tile
variable {D : Recipe} (a : Tile D)

theorem phase_mul (g h : H) : a.phase (g*h) =
    D.offset (a.t,a.R⁻¹,a.phase g) h := by
  have hm : a.chart (g*h) = a.chart g * Heis.scale a.R⁻¹ h := by
    change Heis.scale a.R⁻¹ _ = Heis.scale a.R⁻¹ _ * _
    rw [← map_mul,mul_assoc]
  unfold phase
  rw [hm]
  ext <;> simp [Recipe.offset,Recipe.phase]
  ring

theorem parameter (g : H) (hg : a.height g ∈ Ico (0:ℝ) 1) :
    ∃ s ∈ D.domain, s.1 = a.t ∧ ∀ h, a.response (g*h) = D.prototype s h := by
  let f : ℝ → H → V →L[ℝ] V := fun x => D.prototype (a.t,a.R⁻¹,x,a.height g)
  have hp : Function.Periodic f (2*Real.pi) := by
    intro x
    funext h
    simp only [f,Recipe.prototype,Recipe.offset]
    rw [add_right_comm x,(D.response_packet _).period _ a.valid]
  obtain ⟨x,hx,he⟩ := hp.exists_mem_Ico (by positivity) (a.phase g).1 0
  rw [zero_add] at hx
  refine ⟨(a.t,a.R⁻¹,x,a.height g),
    ⟨abs_le.mp a.small,a.unit,Ico_subset_Icc_self hx,Ico_subset_Icc_self hg⟩,rfl,fun h => ?_⟩
  rw [response,a.phase_mul]
  exact congrFun he h

end Tile

end QINilpotent.PaperI.Examples.Contact
