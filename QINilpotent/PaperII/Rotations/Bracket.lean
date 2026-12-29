module

public import QINilpotent.PaperII.Rotations.Induced

/-! Both actions preserve the Lie bracket. When the skew
centraliser vanishes, lifting is inverse to the action on the
generators and itself preserves brackets. -/
@[expose] public section
namespace QINilpotent.PaperII.Rotations
open Module
open scoped RealInnerProductSpace InnerProduct

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {A B : Module.End ℝ U} {u v w : U}
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    {a b z : Z} {L : Module.End ℝ Z}
variable (s : System U Z)

theorem Frame.commutator (f : Frame U) (h : A ∈ f.skew) (k : B ∈ f.skew) :
    A * B - B * A ∈ f.skew := by
  intro u v
  rw [LinearMap.sub_apply,map_sub,LinearMap.sub_apply,LinearMap.sub_apply,map_sub]
  simp only [mul_apply_eq_comp,h _ _,k _ _,neg_neg]
  abel

variable {s}

theorem System.Acts.bracket {M : Module.End ℝ Z} (h : s.Acts A L) (k : s.Acts B M) :
    s.Acts (A * B - B * A) (L * M - M * L) := by
  refine ⟨s.short.commutator h.short k.short,s.long.commutator h.long k.long,fun z => ?_⟩
  rw [LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,map_sub,← h.action,
    ← k.action,← k.action,← h.action]
  noncomm_ring

theorem System.Acts.eq_lift (h : s.Acts A L) (k : s.central = ⊥) : A = s.lift L := by
  have t := h.residual
  rwa [k,Submodule.mem_bot,sub_eq_zero] at t

theorem System.Acts.induced_eq (h : s.Acts A L) (p : 0 < finrank ℝ U) :
    s.induced A = L := by
  apply LinearMap.ext
  intro z
  exact s.injective p ((s.induced_apply p (A := A)
    (fun z => ⟨_,(h.action z).symm⟩) z).symm.trans (h.action z))

variable (s)

theorem System.lift_bracket {M : Module.End ℝ Z} (k : s.central = ⊥)
    (l : L ∈ s.long.skew) (m : M ∈ s.long.skew) :
    s.lift (L * M - M * L) = s.lift L * s.lift M - s.lift M * s.lift L :=
  (((s.lift_action l).bracket (s.lift_action m)).eq_lift k).symm

noncomputable def System.equivalence (p : 0 < finrank ℝ U) (k : s.central = ⊥) :
    s.long.skew ≃ₗ[ℝ] s.normaliser where
  toFun L := ⟨s.lift L.val,_,s.lift_action L.property⟩
  invFun A := ⟨s.induced A.val,by
    obtain ⟨L,h⟩ := A.property
    rw [h.induced_eq p]
    exact h.long⟩
  left_inv L := Subtype.ext ((s.lift_action L.property).induced_eq p)
  right_inv A := by
    apply Subtype.ext
    obtain ⟨L,h⟩ := A.property
    change s.lift (s.induced A.val) = A.val
    rw [h.induced_eq p,← h.eq_lift k]
  map_add' L M := Subtype.ext (((s.lift_action L.property).add
    (s.lift_action M.property)).eq_lift k).symm
  map_smul' r L := Subtype.ext (((s.lift_action L.property).smul r).eq_lift k).symm

end QINilpotent.PaperII.Rotations
