module

public import QINilpotent.PaperII.AuditExamples.Free

/-! The Engel group is precisely the quotient by the central bracket of the second horizontal generator with the second layer. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Examples
open Module Set Filter Topology Metric NNReal
open scoped ContDiff



noncomputable def forget : G full →* G single where
  toFun g := ⟨g.coord.1,g.coord.2.1,g.coord.2.2.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem forget_continuous : Continuous forget := by
  let f : L Plane → L ℝ := fun x => (x.1,x.2.1,x.2.2.1)
  have c : Continuous f := by unfold f; fun_prop
  exact (chart single).continuous.comp (c.comp (chart full).symm.continuous)

theorem forget_surjective : Function.Surjective forget := by
  intro g
  exact ⟨⟨g.coord.1,g.coord.2.1,(g.coord.2.2,0)⟩,rfl⟩

theorem forget_kernel (g : G full) :
    g ∈ forget.ker ↔ ∃ t : ℝ, g = (e full).exp
      (t • (e full).ad (incl Plane Y) ((e full).ad (incl Plane X) (incl Plane Y))) := by
  rw [triple,XY,one_smul]
  constructor
  · intro h
    have d : (g.coord.1,g.coord.2.1,g.coord.2.2.1) = (0,0,0) :=
      congrArg G.coord (MonoidHom.mem_ker.mp h)
    refine ⟨g.coord.2.2.2,G.ext ?_⟩
    change g.coord = _ • third Plane (full Y)
    obtain ⟨a,b,c⟩ := Prod.mk.inj d |>.imp_right Prod.mk.inj
    ext <;> simp [third,full,Y,a,b,c]
  · rintro ⟨t,rfl⟩
    apply MonoidHom.mem_ker.mpr
    apply G.ext
    change ((t • third Plane (full Y)).1,(t • third Plane (full Y)).2.1,
      (t • third Plane (full Y)).2.2.1) = (0 : L ℝ)
    simp [third,full,Y]

theorem forget_generator (v : Plane) :
    forget ((e full).exp (incl Plane v)) = (e single).exp (incl ℝ v) := rfl

end QINilpotent.PaperII.Audit.Examples
