module

public import QINilpotent.PaperII.TraceCasimir.Trace

/-! Invariance of the trace form makes the adjoint matrices in dual bases negative transposes. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {F G : End K W} {x y : W}
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι : Type*} [DecidableEq ι] {A : Datum ι} (t : Chevalley K A (End K W))
variable {J : Type*} [Fintype J] [DecidableEq J] (h : (tracePair t).Nondegenerate)
    (b : Basis J K t.generated)

noncomputable abbrev dualFrame := (tracePair t).dualBasis h b

theorem dual_coord (i : J) (z : t.generated) :
    tracePair t (dualFrame t h b i) z = b.repr z i := by
  let T := tracePair t
  have a : T.IsSymm := ⟨trace_symm t⟩
  have e := LinearMap.BilinForm.dualBasis_repr_apply h (dualFrame t h b) z i
  rw [dualFrame,LinearMap.BilinForm.dualBasis_dualBasis h a] at e
  rw [trace_symm]
  exact e.symm

theorem bracket_coord (x : t.generated) (i j : J) :
    (dualFrame t h b).repr ⁅dualFrame t h b i,x⁆ j = b.repr ⁅x,b j⁆ i := by
  rw [dualFrame,LinearMap.BilinForm.dualBasis_repr_apply,trace_inv]
  exact dual_coord t h b i _

omit [DecidableEq J] in
theorem expand_frame (x : t.generated) :
    (∑ i, (b.repr x i) • t.generated.incl (b i)) = t.generated.incl x := by
  simpa only [map_sum,map_smul] using congrArg t.generated.incl (b.sum_repr x)

theorem dual_commutator (x : t.generated) (i : J) :
    t.generated.incl ⁅dualFrame t h b i,x⁆ =
      ∑ j, (b.repr ⁅x,b j⁆ i) • t.generated.incl (dualFrame t h b j) := by
  have e := expand_frame t (dualFrame t h b) ⁅dualFrame t h b i,x⁆
  simp only [bracket_coord] at e
  exact e.symm

end QINilpotent.PaperII.Serre
