module

public import QINilpotent.PaperII.Orbit.Generators

/-! An endomorphism commuting with the compressed blocks extends
uniquely. The pairing constructs the extension without choosing a basis
or a presentation for each vector. -/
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

def Extends (J : E →L[ℝ] E) (M : cyclic G E →L[ℝ] cyclic G E) : Prop :=
  ∀ A (a : A ∈ principal G) (v : E), M (generator a v) = generator a (J v)

theorem BlockCentral.extend (j : BlockCentral G J) (p : PolarGroup G) :
    ∃ M : cyclic G E →L[ℝ] cyclic G E, Extends J M := by
  have e (x : cyclic G E) : ∃ y : cyclic G E, ∀ B (b : B ∈ principal G) (w : E),
      ⟪y,generator b w⟫ = ⟪x,generator b ((J†) w)⟫ := by
    induction x using generator_induction with
    | gen A a v => exact ⟨_,fun _ b w => j.pairing p a b v w⟩
    | zero => exact ⟨0,fun _ _ _ => by rw [inner_zero_left,inner_zero_left]⟩
    | add x y hx hy =>
      obtain ⟨u,hu⟩ := hx
      obtain ⟨v,hv⟩ := hy
      exact ⟨u+v,fun _ _ _ => by rw [inner_add_left,inner_add_left,hu,hv]⟩
    | smul r x hx =>
      obtain ⟨u,hu⟩ := hx
      exact ⟨r • u,fun _ _ _ => by rw [real_inner_smul_left,real_inner_smul_left,hu]⟩
  choose f hf using e
  let L : cyclic G E →ₗ[ℝ] cyclic G E :=
    { toFun := f
      map_add' := fun x y => generator_ext fun _ _ _ => by
        rw [hf,inner_add_left,inner_add_left,hf,hf]
      map_smul' := fun r x => generator_ext fun _ _ _ => by
        rw [RingHom.id_apply,hf,real_inner_smul_left,real_inner_smul_left,hf] }
  refine ⟨L.toContinuousLinearMap,fun A a v => ?_⟩
  exact generator_ext fun B b w => (hf _ B b w).trans (j.pairing p a b v w).symm

theorem Extends.unique (j : Extends J M) (l : Extends J N) : M = N := by
  apply ContinuousLinearMap.ext
  intro x
  induction x using generator_induction with
  | gen _ a v => rw [j _ a v,l _ a v]
  | zero => rw [map_zero,map_zero]
  | add x y u v => rw [map_add,map_add,u,v]
  | smul r x u => rw [map_smul,map_smul,u]

theorem Extends.mul (j : Extends J M) (l : Extends L N) : Extends (J*L) (M*N) := by
  intro A a v
  change M (N (generator a v)) = _
  rw [l,j]
  rfl

theorem Extends.adjoint (j : Extends J M) (h : BlockCentral G J) (p : PolarGroup G) :
    Extends (J†) (M†) := by
  intro A a w
  apply generator_ext
  intro B b v
  rw [ContinuousLinearMap.adjoint_inner_left,j,real_inner_comm,h.pairing p b a v w,
    real_inner_comm]

theorem Extends.commutes (j : Extends J M) : BlockCentral G M := by
  intro A a
  show M * compress (cyclic G E) (cyclic G E) A = compress (cyclic G E) (cyclic G E) A * M
  apply ContinuousLinearMap.ext
  intro x
  change M (compress _ _ A x) = compress _ _ A (M x)
  induction x using generator_induction with
  | gen B b v => rw [act_generator a,j,j,act_generator a]
  | zero => simp
  | add x y u v => rw [map_add,map_add,map_add,map_add,u,v]
  | smul r x u => rw [map_smul,map_smul,map_smul,map_smul,u]

theorem extends_iff : Extends J M ↔
    (∀ v : E, M (generator (principal_one G) v) = generator (principal_one G) (J v)) ∧
      BlockCentral G M := by
  refine ⟨fun j => ⟨j 1 (principal_one _),j.commutes⟩,?_⟩
  rintro ⟨res,h⟩ A a v
  have e (w : E) : compress (cyclic G E) (cyclic G E) A (generator (principal_one G) w) =
      generator a w := by
    apply Subtype.ext
    rw [compress_value (cyclic_preserved a _)]
    rfl
  have f := DFunLike.congr_fun (h a).eq (generator (principal_one G) v)
  change M (compress _ _ A (generator (principal_one G) v)) =
    compress _ _ A (M (generator (principal_one G) v)) at f
  rwa [e,res,e] at f

theorem red_extension (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (r : Regular G D) (u : Highest G D μ) {J : hSpace T μ →L[ℝ] hSpace T μ}
    (j : Centralises G T J) :
    ∃! M : cyclic G (hSpace T μ) →L[ℝ] cyclic G (hSpace T μ), Extends J M := by
  have m : BlockCentral G J := fun _ a => j.compression t hg p r u a
  obtain ⟨M,w⟩ := m.extend p
  exact ⟨M,w,fun _ e => e.unique w⟩

end QINilpotent.PaperII.Orbit
