module

public import QINilpotent.PaperII.Rotations.Products

/-! Lift a skew endomorphism of the long space to the short
space. Averaging the elementary rotations gives an explicit
preimage in the span of Clifford products. -/
@[expose] public section
namespace QINilpotent.PaperII.Rotations
open Module
open scoped RealInnerProductSpace InnerProduct

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {A B : Module.End ℝ U} {u v w : U}
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    {a b z : Z} {L : Module.End ℝ Z}
variable (s : System U Z)

noncomputable def System.lift (L : Module.End ℝ Z) : Module.End ℝ U :=
  (4 : ℝ)⁻¹ • ∑ i, s.J (s.long.e i) * s.J (L (s.long.e i))

theorem System.lift_mem (h : L ∈ s.long.skew) : s.lift L ∈ s.products :=
  s.products.smul_mem _ (s.products.sum_mem fun i _ =>
    s.product_mem (s.long.perp h (s.long.e i)))

theorem System.lift_action (h : L ∈ s.long.skew) : s.Acts (s.lift L) L := by
  obtain ⟨_,k⟩ := s.products_le (s.lift_mem h)
  refine ⟨k.short,h,fun z => ?_⟩
  have t := congrArg (fun M : Module.End ℝ Z => s.J (M z)) (s.long.planes h)
  simp only [LinearMap.sum_apply,map_sum,LinearMap.smul_apply,map_smul] at t
  rw [System.lift,smul_mul_assoc,mul_smul_comm,← smul_sub,Finset.sum_mul,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  simp only [s.commutator,← Finset.smul_sum,t,smul_smul]
  norm_num

variable {s}

theorem System.Acts.residual (h : s.Acts A L) : A - s.lift L ∈ s.central := by
  have k := s.lift_action h.long
  change s.Acts _ _
  refine ⟨s.short.skew.sub_mem h.short k.short,s.long.skew.zero_mem,fun z => ?_⟩
  rw [sub_mul,mul_sub,sub_sub_sub_comm,h.action,k.action,sub_self,LinearMap.zero_apply,map_zero]

variable (s)

theorem System.decompose : s.normaliser = s.central ⊔ s.products := by
  refine le_antisymm ?_ (sup_le s.central_le s.products_le)
  rintro A ⟨L,h⟩
  exact Submodule.mem_sup.mpr ⟨_,h.residual,_,s.lift_mem h.long,sub_add_cancel _ _⟩

end QINilpotent.PaperII.Rotations
