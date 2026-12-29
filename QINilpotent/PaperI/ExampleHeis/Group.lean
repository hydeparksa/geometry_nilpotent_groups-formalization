module

public import QINilpotent.PaperI.ExampleHeis.Chart

/-! The plane projection and the standard central flag in contact coordinates. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis
open Module Set Filter Topology
open scoped ContDiff

noncomputable def hor : V →ₗ[ℝ] Plane := LinearMap.fst _ _ _
noncomputable def centre : Submodule ℝ V := LinearMap.ker hor

theorem mem_centre (v : V) : v ∈ centre ↔ v.1 = 0 := Iff.rfl

noncomputable def C : CentralFiltration e 2 where
  smooth := smooth
  stage n := match n with
    | 0 => ⊤
    | 1 => centre
    | _+2 => ⊥
  start := rfl
  stop := rfl
  nested := by
    intro i j h
    match i, j with
    | 0, _ => exact le_top
    | 1, 0 => omega
    | 1, 1 => exact le_rfl
    | _+2, 0 | _+2, 1 => omega
    | _+1, _+2 => exact bot_le
  lower := by
    intro x n y hy
    rw [bracket]
    match n with
    | 0 => exact Submodule.smul_mem centre _ (show Z ∈ centre from rfl)
    | 1 =>
      have hz := (mem_centre y).mp hy
      simp [hz,area]
    | _+2 =>
      have hz : y = 0 := hy
      simp [hz,area]

@[simp] theorem expX (t : ℝ) : e.exp (t • X) = ⟨t,0,0⟩ := by
  ext <;> simp [e,X]

@[simp] theorem expY (t : ℝ) : e.exp (t • Y) = ⟨0,t,0⟩ := by
  ext <;> simp [e,Y]

@[simp] theorem expZ (t : ℝ) : e.exp (t • Z) = ⟨0,0,t⟩ := by
  ext <;> simp [e,Z]

theorem spans (g : H) :
    ∃ r s t : ℝ, g = e.exp (r • Z) * e.exp (s • X) * e.exp (t • Y) :=
  ⟨g.z,g.x,g.y,by ext <;> simp⟩

theorem central (g : H) (t : ℝ) : Commute g (e.exp (t • Z)) := by
  show _ * _ = _ * _
  ext <;> simp [add_comm]

theorem commutator (g h : H) :
    g*h*g⁻¹*h⁻¹ = e.exp ((g.x*h.y-g.y*h.x) • Z) := by
  ext <;> simp; ring

end QINilpotent.PaperI.Examples.Heis
