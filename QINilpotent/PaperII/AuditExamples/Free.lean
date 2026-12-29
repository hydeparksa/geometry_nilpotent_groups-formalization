module

public import QINilpotent.PaperII.AuditExamples.Lift

/-! Universal property of the free step-three exponential group on two generators. The two independent central brackets detect the entire horizontal layer. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Examples
open Module Set Filter Topology Metric NNReal
open scoped ContDiff

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ExpChart H M}
    (C : CentralFiltration d 3) (f : Plane →ₗ[ℝ] M)

variable [FiniteDimensional ℝ M]
include C in
theorem universal :
    ∃! F : G full →* H, Continuous F ∧
      ∀ v, F ((e full).exp (incl Plane v)) = d.exp (f v) := by
  let F : G full →* H := {
    toFun := fun g => d.exp (lift d f ((e full).exp.symm g))
    map_one' := by
      change d.exp (lift d f 0) = 1
      rw [map_zero,d.zero]
    map_mul' := by
      intro g h
      obtain ⟨x,rfl⟩ := (e full).exp.surjective g
      obtain ⟨y,rfl⟩ := (e full).exp.surjective h
      simp only [Homeomorph.symm_apply_apply]
      change d.exp (lift d f ((e full).product (x,y))) = _
      rw [lift_product C,ExpChart.product,d.exp.apply_symm_apply] }
  have m (v) : F ((e full).exp (incl Plane v)) = d.exp (f v) := congrArg d.exp (lift_incl f v)
  refine ⟨F,⟨d.exp.continuous.comp ((lift d f).continuous_of_finiteDimensional.comp
    (e full).exp.symm.continuous),m⟩,?_⟩
  rintro T ⟨_,u⟩
  have t : T.eqLocus F = ⊤ := free_layers.all (fun v => (u v).trans (m v).symm)
  exact MonoidHom.ext ((T.eqLocus F).eq_top_iff'.mp t)

theorem triple {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (q : Plane →ₗ[ℝ] Z) (x y z : Plane) :
    (e q).ad (incl Z x) ((e q).ad (incl Z y) (incl Z z)) =
      third Z (q (area y z • x)) := by rw [pair,next]

theorem independent :
    LinearIndependent ℝ ![(e full).ad (incl Plane X) (second Plane 1),
      (e full).ad (incl Plane Y) (second Plane 1)] := by
  rw [next,next,one_smul,one_smul,Fintype.linearIndependent_iff]
  intro a t i
  rw [Fin.sum_univ_two] at t
  have b := congrArg (fun z : L Plane => z.2.2) t
  simp [third,full,X,Y] at b
  fin_cases i
  · exact b.1
  exact b.2

theorem free_first (v : Plane) (z : ∀ b ∈ layers Plane 1, (e full).ad (incl Plane v) b = 0) :
    v = 0 := by
  have t := z (second Plane 1) ⟨_,rfl⟩
  rw [next,one_smul] at t
  exact congrArg (fun x : L Plane => x.2.2) t

end QINilpotent.PaperII.Audit.Examples
