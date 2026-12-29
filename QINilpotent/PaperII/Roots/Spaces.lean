module

public import QINilpotent.PaperII.Roots.Horizontal

/-! Restricted root spaces, including the neutral space. Transposition
reverses roots, the bracket adds them and the action shifts horizontal weights. -/
@[expose] public section
namespace QINilpotent.PaperII.Roots
open Module Filter Topology Set Metric Variation Adapted MatrixGroup
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}

def rootSpace (G : Subgroup (V ≃ₗ[ℝ] V)) (T : Submodule ℝ (V →L[ℝ] V)) (α : T →ₗ[ℝ] ℝ) :
    Submodule ℝ (V →L[ℝ] V) where
  carrier := {X | X ∈ alg G ∧ ∀ H : T, br H.val X = α H • X}
  zero_mem' := ⟨Submodule.zero_mem _,fun H => by rw [map_zero,smul_zero]⟩
  add_mem' := fun {A B} h k => ⟨Submodule.add_mem _ h.1 k.1,fun H => by
    rw [map_add,h.2 H,k.2 H,smul_add]⟩
  smul_mem' := fun r A h => ⟨Submodule.smul_mem _ r h.1,fun H => by
    rw [map_smul,h.2 H,smul_comm]⟩

def adjointWeights (G : Subgroup (V ≃ₗ[ℝ] V)) (T : Submodule ℝ (V →L[ℝ] V)) :=
  {α | rootSpace G T α ≠ ⊥}

def roots (G : Subgroup (V ≃ₗ[ℝ] V)) (T : Submodule ℝ (V →L[ℝ] V)) :=
  {α | α ∈ adjointWeights G T ∧ α ≠ 0}

theorem mem_adjointWeights : α ∈ adjointWeights G T ↔ ∃ X ∈ rootSpace G T α, X ≠ 0 :=
  (rootSpace G T α).ne_bot_iff

theorem root_le (G : Subgroup (V ≃ₗ[ℝ] V)) (T : Submodule ℝ (V →L[ℝ] V))
    (α : T →ₗ[ℝ] ℝ) : rootSpace G T α ≤ alg G := fun _ h => h.1

theorem root_bracket (hg : ClosedGroup G) (a : X ∈ rootSpace G T α) (b : Y ∈ rootSpace G T β) :
    br X Y ∈ rootSpace G T (α+β) := by
  refine ⟨hg.bracket a.1 b.1,fun H => ?_⟩
  rw [br_jacobi,a.2 H,b.2 H,map_smul br,LinearMap.smul_apply,map_smul,LinearMap.add_apply,add_smul]

theorem Torus.adj_root (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (a : X ∈ rootSpace G T α) : X† ∈ rootSpace G T (-α) := by
  refine ⟨adj_alg hg p a.1,fun H => ?_⟩
  have e := congrArg (fun B : V →L[ℝ] V => B†) (a.2 H)
  simp only [br_adj,t.sym H.property,adj_smul] at e
  rw [br_skew,e,LinearMap.neg_apply,neg_smul]

theorem root_shift (a : X ∈ rootSpace G T α) (b : x ∈ hSpace T μ) : X x ∈ hSpace T (μ+α) := by
  apply mem_hSpace.mpr
  intro H
  have e := DFunLike.congr_fun (a.2 H) x
  change H.val (X x) - X (H.val x) = α H • X x at e
  rw [mem_hSpace.mp b H,map_smul] at e
  rw [LinearMap.add_apply,add_smul,add_comm]
  exact sub_eq_iff_eq_add.mp e

theorem Torus.root_orthogonal (t : Torus G T) (d : α ≠ β) (a : X ∈ rootSpace G T α)
    (b : Y ∈ rootSpace G T β) : frob X Y = 0 := by
  obtain ⟨H,h⟩ := DFunLike.ne_iff.mp d
  have e := frob_br H.val X Y
  rw [t.sym H.property,a.2 H,b.2 H,map_smul frob,LinearMap.smul_apply,map_smul,
    smul_eq_mul,smul_eq_mul] at e
  exact (mul_eq_mul_right_iff.mp e).resolve_left h

theorem root_derived (h : T ≤ alg G) (a : X ∈ rootSpace G T α) (n : α ≠ 0) :
    X ∈ derived (alg G) := by
  obtain ⟨H,d⟩ := DFunLike.ne_iff.mp n
  have m := mem_derived (h H.property) a.1
  rw [a.2 H] at m
  simpa only [inv_smul_smul₀ (show α H ≠ 0 from d)] using (derived (alg G)).smul_mem (α H)⁻¹ m

end QINilpotent.PaperII.Roots
