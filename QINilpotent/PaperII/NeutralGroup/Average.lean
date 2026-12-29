module

public import QINilpotent.PaperII.NeutralGroup.Reflection

/-! The part of the rotation formula obtained by conjugating a
plane by the Clifford generators. In long dimensions one and
three this sum lies in the centraliser. -/
@[expose] public section
namespace QINilpotent.PaperII.Rotations
open Module
open scoped RealInnerProductSpace InnerProduct

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {A B : Module.End ℝ U} {u v w : U}
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    {a b z : Z} {L : Module.End ℝ Z}
variable (s : System U Z)

noncomputable def System.average (A : Module.End ℝ U) : Module.End ℝ U :=
  s.D A - s.J (s.coeff A)

theorem System.average_one (h : s.compatible) (r : finrank ℝ Z = 1) (p : 0 < finrank ℝ U)
    (a : A ∈ s.short.skew) : s.average A ∈ s.central := by
  have v := (s.complex h p r).2
  have e := (s.complex h p r).1.trans (s.complex_normaliser r)
  rw [← e,v]
  have k : s.D A ∈ s.image := ⟨_,a,rfl⟩
  rw [v] at k
  exact Submodule.sub_mem _ k (Submodule.mem_sup_right (LinearMap.mem_range_self _ _))

theorem System.average_three (h : s.compatible) (r : finrank ℝ Z = 3) (p : 0 < finrank ℝ U)
    (q : s.products ≤ LinearMap.range s.J) (a : A ∈ s.short.skew) :
    s.average A ∈ s.central := by
  have k : s.D A ∈ s.image := ⟨_,a,rfl⟩
  rw [(s.quaternionic h p r q).2] at k
  obtain ⟨B,b,_,⟨z,rfl⟩,e⟩ := Submodule.mem_sup.mp k
  have f := congrArg s.coeff e
  rw [map_add,s.central_orthogonal (by omega) b,zero_add,s.coeff_J,s.coeff_D,r] at f
  norm_num at f
  have t := smul_right_injective _ (by positivity : (finrank ℝ U : ℝ) / 2 ≠ 0) f
  rw [System.average,← e,t,add_sub_cancel_right]
  exact b

theorem System.average_negative {R : Module.End ℝ U} (c : ∀ z, Commute R (s.J z))
    (h : A * R = -A) : s.average A * R = -s.average A := by
  rw [System.average,s.D_apply,add_sub_cancel_right,sub_mul,h,Finset.sum_mul]
  have e (z : Z) : s.J z * A * s.J z * R = -(s.J z * A * s.J z) := by
    rw [mul_assoc,← (c z).eq,← mul_assoc, mul_assoc (s.J z) A R,h,mul_neg,neg_mul]
  simp only [e,Finset.sum_neg_distrib,neg_sub_neg,neg_sub]

theorem System.average_ne (x : s.short.dot u u = 1) (y : s.short.dot v v = 1)
    (o : s.short.dot u v = 0) : s.average (s.short.plane u v) ≠ 0 := by
  have z : s.cross u u = 0 := by
    rw [System.cross,Frame.plane,sub_self,map_zero]
  have e : s.cross v u = -s.cross u v := by
    rw [System.cross,System.cross,Frame.plane,Frame.plane,← neg_sub,map_neg]
  have p := s.long.nonneg (s.cross u v)
  rw [s.dot_cross] at p
  intro n
  have t := DFunLike.congr_fun n u
  rw [System.average,LinearMap.sub_apply,s.plane_formula,← System.cross,
    s.short.plane_apply,s.short.symm v u,x,o,zero_smul,one_smul,z,e,map_zero,
    LinearMap.zero_apply,map_neg,LinearMap.neg_apply,LinearMap.zero_apply] at t
  have b := congrArg (fun w => s.short.dot w v) t
  simp only [map_sub,LinearMap.sub_apply,map_neg,LinearMap.neg_apply,
    map_zero,LinearMap.zero_apply,y] at b
  linarith

end QINilpotent.PaperII.Rotations
