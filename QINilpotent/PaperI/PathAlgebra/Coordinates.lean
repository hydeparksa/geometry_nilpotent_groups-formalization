module

public import QINilpotent.PaperI.PathAlgebra.Brackets

/-! Successive linear coordinates and the parts visible to higher brackets. -/
@[expose] public section
namespace QINilpotent.PaperI.Detection
open Module Set
open Mark Scaling Submodule LieSubmodule

variable {H : Type*} [LieRing H] [LieAlgebra ℝ H] {N : LieIdeal ℝ H}
    {U W Z : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup Z] [Module ℝ Z]
    (V : Piece N (second N) U) (T : Piece (second N) (third N) W) (q : H →ₗ[ℝ] Z)
    {C : Submodule ℝ U}
    {x y a b c : H}

noncomputable def outside (M : Submodule ℝ U) : U →ₗ[ℝ] U :=
  LinearMap.id - (choose_projection M).choose

theorem inside (M : Submodule ℝ U) (x : U) : x - outside M x ∈ M := by
  simp only [outside,LinearMap.sub_apply,LinearMap.id_apply,sub_sub_cancel]
  exact (choose_projection M).choose_spec.1 x

theorem outside_kill {M : Submodule ℝ U} {x : U} (hx : x ∈ M) : outside M x = 0 :=
  sub_eq_zero.mpr ((choose_projection M).choose_spec.2 x hx).symm

noncomputable def head₁ := V.s.comp V.p
noncomputable def tail₂ := LinearMap.id - head₁ V
noncomputable def read₂ := T.p.comp (tail₂ V)
noncomputable def tail₃ := tail₂ V - T.s.comp (read₂ V T)
noncomputable def slow₁ (C : Submodule ℝ U) := V.s.comp ((outside C).comp V.p)
noncomputable def slow₂ := (outside (silentTwo N q)).comp (tail₂ V)
noncomputable def slow₃ := (outside (silentThree N q)).comp (tail₃ V T)

theorem head_mem (x : H) : head₁ V x ∈ N := V.mem _
theorem tail_mem (hx : x ∈ N) : tail₂ V x ∈ second N := by
  change x - V.s (V.p x) ∈ _
  rw [← neg_sub]
  exact (second N).neg_mem (V.diff _ hx)

theorem rest_mem (hx : x ∈ N) : tail₃ V T x ∈ third N := by
  change tail₂ V x - T.s (T.p (tail₂ V x)) ∈ _
  rw [← neg_sub]
  exact (third N).neg_mem (T.diff _ (tail_mem V hx))

theorem head_tail (x : H) : head₁ V x + tail₂ V x = x := add_sub_cancel _ _
theorem read_tail (x : H) : T.s (read₂ V T x) + tail₃ V T x = tail₂ V x := add_sub_cancel _ _

theorem tail_fixed (hx : x ∈ second N) : tail₂ V x = x := by
  simp [tail₂,head₁,V.kill x hx]

theorem rest_fixed (hx : x ∈ third N) : tail₃ V T x = x := by
  simp [tail₃,read₂,tail_fixed V (third_le N hx),T.kill _ hx]

end QINilpotent.PaperI.Detection
