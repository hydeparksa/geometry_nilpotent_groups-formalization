module

public import QINilpotent.PaperI.ExamplePulse.Rate

/-! A single scale, with its rotated dilation, action on the compact quotient and sampled displacement. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Pulse
open Module Set Filter Topology
open Heis Contact Real Metric MeasureTheory Paths Heis.Turn
open Contact.Waves (A smoothA)
open scoped NNReal ENNReal


structure Block where
  r : ℝ
  ge : 1 ≤ r
  t : ℝ
  nonneg : 0 ≤ t
  small : t ≤ D.time
  d : Direction

namespace Block
variable (B : Block)


theorem pos : 0 < B.r := zero_lt_one.trans_le B.ge

theorem unit : B.r⁻¹ ∈ Icc (0:ℝ) 1 :=
  ⟨inv_nonneg.mpr B.pos.le,inv_le_one_of_one_le₀ B.ge⟩

theorem available : |B.t| ≤ D.time := (abs_of_nonneg B.nonneg).le.trans B.small

theorem valid : |B.t| < D.δ := D.valid (B.available.trans D.time_le)

noncomputable def lower : H →* H := (scale B.r⁻¹).comp (rot B.d)

noncomputable def lift : H →* H := (rot (rev B.d)).comp (scale B.r)

theorem surj : Function.Surjective B.lower := by
  intro g
  refine ⟨B.lift g,?_⟩
  have he (h : H) : rot B.d (rot (rev B.d) h) = h := by simpa using undo (rev B.d) h
  simp [lower,lift,he,scale_mul,B.pos.ne']

@[fun_prop] theorem continuous_lower : Continuous B.lower :=
  (Smooth.scale _).cont.comp (continuous_rot _)

@[fun_prop] theorem continuous_lift : Continuous B.lift :=
  (continuous_rot _).comp (Smooth.scale _).cont

theorem centre (z : ℝ) :
    B.lower (e.exp (z • Z)) = e.exp ((B.r⁻¹^2*z) • Z) := by
  rw [lower,MonoidHom.comp_apply,rotates_Z,expZ,expZ]
  ext <;> simp

noncomputable def act (s : Lattice.Space) (g : H) := Lattice.shift s (B.lower g)

@[simp] theorem act_one (s : Lattice.Space) : B.act s 1 = s := by simp [act]

@[simp] theorem act_mul (s : Lattice.Space) (g h : H) : B.act s (g*h) = B.act (B.act s g) h :=
  by simp [act]

@[fun_prop] theorem continuous_act {A : Type*} [TopologicalSpace A] {f : A → Lattice.Space}
    {g : A → H} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => B.act (f x) (g x)) :=
  Lattice.continuous_shift hf (B.continuous_lower.comp hg)

noncomputable def disp (s : Lattice.Space) : H :=
  B.lift (D.shift B.t (angle s))

@[fun_prop] theorem continuous_disp : Continuous B.disp := by
  have a := (evaluation (D.moved B.valid)).1
  have b := (evaluation (D.central_packet.slice B.valid)).1
  exact B.continuous_lift.comp
    (H.continuous_mk a.fst a.snd (continuous_const.mul b))

noncomputable def base (s : Lattice.Space) (g : H) :=
  (B.disp s)⁻¹ * (g * B.disp (B.act s g))

end Block

end QINilpotent.PaperI.Examples.Pulse
