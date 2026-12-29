module

public import QINilpotent.PaperII.Orbit.Commutant

/-! Generators of a cyclic summand and the identity that moves J
across the pairing. It will give well-definedness and the transpose rule. -/
@[expose] public section
namespace QINilpotent.PaperII.Orbit
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {E F W : Submodule ℝ V}
    {J L : E →L[ℝ] E} {M N : cyclic G E →L[ℝ] cyclic G E}

noncomputable def generator (a : A ∈ principal G) (v : E) : cyclic G E :=
  ⟨_,mem_cyclic a v.property⟩

theorem generator_induction {motive : cyclic G E → Prop}
    (gen : ∀ A (a : A ∈ principal G) (v : E), motive (generator a v))
    (zero : motive 0) (add : ∀ x y, motive x → motive y → motive (x+y))
    (smul : ∀ (r : ℝ) x, motive x → motive (r • x)) (x : cyclic G E) : motive x := by
  obtain ⟨x,h⟩ := x
  unfold cyclic at h
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨A,a,v,e,rfl⟩ := hy
    exact gen A a ⟨v,e⟩
  | zero => exact zero
  | add x y _ _ u v => exact add _ _ u v
  | smul r x _ u => exact smul _ _ u

theorem generator_ext {u v : cyclic G E} (h : ∀ A (a : A ∈ principal G) (x : E),
    ⟪u,generator a x⟫ = ⟪v,generator a x⟫) : u = v := by
  apply ext_inner_right ℝ
  intro w
  induction w using generator_induction with
  | gen A a x => exact h _ a x
  | zero => rw [inner_zero_right,inner_zero_right]
  | add x y u v => rw [inner_add_right,inner_add_right,u,v]
  | smul r x u => rw [real_inner_smul_right,real_inner_smul_right,u]

theorem generator_pair (a : A ∈ principal G) (b : B ∈ principal G) (v w : E) :
    ⟪generator a v,generator b w⟫ = ⟪compress E E (B† * A) v,w⟫ := by
  rw [compress_inner]
  change ⟪A v.val,B w.val⟫ = ⟪(B†) (A v.val),w.val⟫
  rw [ContinuousLinearMap.adjoint_inner_left]

def BlockCentral (G : Subgroup (V ≃ₗ[ℝ] V)) (J : E →L[ℝ] E) : Prop :=
  ∀ ⦃A⦄, A ∈ principal G → Commute J (compress E E A)

theorem BlockCentral.pairing (j : BlockCentral G J) (p : PolarGroup G)
    (a : A ∈ principal G) (b : B ∈ principal G) (v w : E) :
    ⟪generator a (J v),generator b w⟫ = ⟪generator a v,generator b ((J†) w)⟫ := by
  rw [generator_pair,generator_pair,ContinuousLinearMap.adjoint_inner_right]
  have e := (j (principal_mul (adj_principal p b) a)).eq
  change ⟪(compress E E (B† * A) * J) v,w⟫ = ⟪(J * compress E E (B† * A)) v,w⟫
  rw [e]

theorem act_generator (a : A ∈ principal G) (b : B ∈ principal G) (v : E) :
    compress (cyclic G E) (cyclic G E) A (generator b v) = generator (principal_mul a b) v :=
  Subtype.ext (compress_value (cyclic_preserved a E) _)

end QINilpotent.PaperII.Orbit
