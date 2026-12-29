module

public import QINilpotent.PaperII.Rotations.Seven

/-! Evaluate mult:D on elementary rotations. The coefficient
on a generator recovers the long bracket, so the resulting
formula can be compared directly with Jacobi on root vectors. -/
@[expose] public section
namespace QINilpotent.PaperII.Rotations
open Module
open scoped RealInnerProductSpace InnerProduct

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {A B : Module.End ℝ U} {u v w : U}
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    {a b z : Z} {L : Module.End ℝ Z}
variable (s : System U Z)

theorem Frame.pair_plane (f : Frame U) (h : A ∈ f.skew) (u v : U) :
    pair A (f.plane u v) = f.dot (A u) v := by
  have e : A * f.plane u v =
      (f.dot u).smulRight (A v) - (f.dot v).smulRight (A u) := by
    apply LinearMap.ext
    intro w
    rw [mul_apply_eq_comp,f.plane_apply,map_sub,map_smul,map_smul]
    rfl
  rw [pair_apply,e,map_sub,LinearMap.trace_smulRight,LinearMap.trace_smulRight,
    f.symm v,h u v]
  ring

noncomputable def System.cross (u v : U) : Z := s.coeff (s.short.plane u v)

theorem System.dot_cross (u v : U) (z : Z) :
    s.long.dot z (s.cross u v) = s.short.dot (s.J z u) v := by
  rw [System.cross,s.dot_coeff,s.short.pair_plane (s.skew z)]

theorem System.expand_cross (u v w : U) :
    s.J (s.cross u v) w =
      ∑ i, s.short.dot (s.J (s.long.e i) u) v • s.J (s.long.e i) w := by
  simp only [System.cross,s.coeff_apply,s.short.pair_plane (s.skew _),
    map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]

theorem System.plane_formula (u v w : U) :
    s.D (s.short.plane u v) w = s.short.plane u v w -
      (s.J (s.cross v w) u - s.J (s.cross u w) v - s.J (s.cross u v) w) := by
  have e (i : Fin (finrank ℝ Z)) (x : U) :
      s.short.dot x (s.J (s.long.e i) w) = -s.short.dot (s.J (s.long.e i) x) w := by
    rw [s.skew _ _ _,neg_neg]
  rw [s.D_apply,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.sum_apply,
    ← System.cross]
  simp only [mul_apply_eq_comp,s.short.plane_apply,e,map_sub,map_smul,map_neg,neg_smul,
    Finset.sum_sub_distrib,Finset.sum_neg_distrib,s.expand_cross]
  abel

end QINilpotent.PaperII.Rotations
