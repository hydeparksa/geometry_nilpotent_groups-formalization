module

public import QINilpotent.PaperI.ExampleEngel.Bounds
public import QINilpotent.PaperI.NetLimits.Rebase

/-! Two fixed maps obtained on the constant-angle annuli. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Engel
open Module Set Filter Topology
open scoped ContDiff
open Heis (Plane area)

open Geometry Twist

noncomputable def sign (b : Bool) : ℝ := cond b (-1) 1
noncomputable def c (b : Bool) : Plane := (cond b 2 (5/2),0)
noncomputable def base (b : Bool) (n : ℕ) : G := ⟨0,0,R n • c b,0,0⟩

noncomputable def point (b : Bool) : G →* G where
  toFun g := ⟨g.x,g.y,sign b • g.v,g.w,g.z⟩
  map_one' := by simp [G.one_def]
  map_mul' g h := by cases b <;> simp [sign,G.mul_def,G.mul,area]

theorem fixed (b : Bool) (g : G) : rebased (point b) g = point b := by
  funext h
  simp [rebased]

theorem generator (b : Bool) (v : L) : point b (e.exp v) = e.exp (scale (sign b) v) := by
  change point b (exp v) = exp (scale (sign b) v)
  rfl

theorem plateau (b : Bool) :
    ∀ᶠ u in 𝓝 (c b), ∀ n : ℕ, ∀ g : G, (R n)⁻¹ • g.v = u → F Real.pi g = point b g := by
  have hc : ρ (c b) ∈ Ioo (1:ℝ) 9 := by cases b <;> norm_num [c,ρ]
  have hi : ∀ᶠ u in 𝓝 (c b), ρ u ∈ Ioo (1:ℝ) 9 :=
    continuous_ρ.continuousAt.eventually (isOpen_Ioo.mem_nhds hc)
  have he : ∀ᶠ u in 𝓝 (c b), if b then ρ u ∈ Ioo (3:ℝ) 5 else ρ u ∉ Icc (2:ℝ) 6 := by
    cases b
    · exact continuous_ρ.continuousAt.eventually
        (isClosed_Icc.isOpen_compl.mem_nhds (by norm_num [c,ρ] : ρ (c false) ∉ Icc (2:ℝ) 6))
    exact continuous_ρ.continuousAt.eventually
      (isOpen_Ioo.mem_nhds (by norm_num [c,ρ] : ρ (c true) ∈ Ioo (3:ℝ) 5))
  filter_upwards [hi,he] with u hu hh
  rintro n g rfl
  have h := on_band (n := n) (v := g.v) hu Real.pi
  cases b
  · have eq := outer (s := size n g.v) hh Real.pi
    simp [F,point,sign,f,k,h,piece,eq,rot_zero]
  have eq := inner (s := size n g.v) hh Real.pi
  simp [F,point,sign,f,k,h,piece,eq,rot_pi]

end QINilpotent.PaperI.Examples.Engel
