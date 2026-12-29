module

public import QINilpotent.PaperI.ExamplePulse.Recipe

/-! The phase jumps at integral heights. Each strip function vanishes there, so evaluation gives a continuous function on the compact quotient. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Pulse
open Module Set Filter Topology
open Heis Contact Real Metric MeasureTheory Paths Heis.Turn
open Contact.Waves (A smoothA)
open scoped NNReal ENNReal

noncomputable def phase (g : H) : Plane :=
  (2*π*(g.z + ⌊g.y⌋*g.x),Int.fract g.y)

theorem shift_z (g : H) (t : ℝ) :
    phase (g * e.exp (t • Z)) = ((phase g).1 + 2*π*t,(phase g).2) := by
  ext <;> simp [phase]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Plane → E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem periodic (h : Contact.Periodic f) (a : H) (ha : a ∈ Lattice.Γ) (g : H) :
    f (phase (a*g)) = f (phase g) := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩⟩ := ha
  have he : phase (a*g) = ((phase g).1 + (k+j*i+⌊g.y⌋*i) • (2*π),(phase g).2) := by
    ext <;> simp [phase,← hi,← hj,← hk,Int.floor_intCast_add,Int.fract_intCast_add]
    ring
  rw [he]
  have hp : Function.Periodic (fun x => f (x,(phase g).2)) (2*π) := fun x => h x _
  exact hp.zsmul _ _

omit [NormedSpace ℝ E] in
theorem near (h : Contact.Flat f) (g : H) :
    f ∘ phase =ᶠ[𝓝 g] fun x => f (2*π*(x.z+⌊g.y⌋*x.x),x.y-⌊g.y⌋) := by
  have hc : Continuous (fun x : H => |x.y-g.y|) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds
    (by norm_num : |g.y-g.y| < 1/8))] with x hx
  by_cases he : ⌊x.y⌋ = ⌊g.y⌋
  · simp [phase,Int.fract,he]
  have h₁ : (phase x).2 ∉ middle := by
    intro ht
    change x.y-⌊x.y⌋ ∈ Icc (1/8:ℝ) (7/8) at ht
    exact he (Int.floor_eq_iff.mpr
      ⟨by linarith [(abs_lt.mp hx).2,ht.1],by linarith [(abs_lt.mp hx).1,ht.2]⟩).symm
  have h₂ : x.y-⌊g.y⌋ ∉ middle := by
    intro ht
    exact he (Int.floor_eq_iff.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  rw [Function.comp_apply,h _ h₁,h _ h₂]

theorem continuous (h : Strip f) : Continuous (f ∘ phase) := by
  rw [continuous_iff_continuousAt]
  intro g
  exact (h.smooth.continuous.comp (show Continuous
    (fun x : H => (2*π*(x.z+⌊g.y⌋*x.x),x.y-⌊g.y⌋)) by fun_prop)).continuousAt.congr
      (near h.flat g).symm

noncomputable def angle (s : Lattice.Space) := phase (Lattice.rep s)

theorem evaluation (h : Strip f) : Continuous (f ∘ angle) ∧ ∀ g,
    f (angle (Lattice.proj g)) = f (phase g) :=
  Lattice.descend (continuous h) (periodic h.period)

end QINilpotent.PaperI.Examples.Pulse
