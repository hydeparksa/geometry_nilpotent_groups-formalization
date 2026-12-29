module

public import QINilpotent.PaperII.NeutralGroup.Central

/-! The compact neutral group centralises the torus pointwise.
Its identity component contains the flows of all skew neutral
directions. -/
@[expose] public section
namespace QINilpotent.PaperII.DoubleWall
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open Edge
open Rotations
open WallLine

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}

noncomputable def neutralGroup (G : Subgroup (V ≃ₗ[ℝ] V)) (T : Submodule ℝ (V →L[ℝ] V)) :
    Subgroup (V ≃ₗ[ℝ] V) where
  carrier := {a | a ∈ K G ∧ fixesT T (operator a)}
  one_mem' := ⟨(K G).one_mem,fun H => by rw [op_one,rot_one]⟩
  mul_mem' := by
    rintro a b ⟨h,u⟩ ⟨k,v⟩
    exact ⟨(K G).mul_mem h k,fun H => by rw [op_mul,rot_mul,v H,u H]⟩
  inv_mem' := by
    rintro a ⟨h,u⟩
    refine ⟨(K G).inv_mem h,fun H => ?_⟩
    rw [← h.2]
    exact (congrArg (rot ((operator a)†)) (u H)).symm.trans (rot_cancel (mem_operators.mpr h) _)

theorem mem_group :
    A ∈ operators (neutralGroup G T) ↔ A ∈ operators (K G) ∧ fixesT T A := by
  constructor
  · rintro ⟨a,⟨h,u⟩,rfl⟩
    exact ⟨mem_operators.mpr h,u⟩
  · rintro ⟨⟨a,h,rfl⟩,u⟩
    exact ⟨a,⟨h,u⟩,rfl⟩

noncomputable def connected (G : Subgroup (V ≃ₗ[ℝ] V)) (T : Submodule ℝ (V →L[ℝ] V)) :=
  MatrixGroup.principal (neutralGroup G T)

theorem connected_compact (c : ClosedGroup G) (T : Submodule ℝ (V →L[ℝ] V)) :
    IsCompact (connected G T) := by
  have e : operators (neutralGroup G T) = operators (K G) ∩ {A | fixesT T A} :=
    Set.ext fun _ => mem_group
  have : CompactSpace (operators (neutralGroup G T)) := isCompact_iff_compactSpace.mp
    (by rw [e]; exact c.compact.inter_right (fixesT.closed T))
  rw [connected,MatrixGroup.principal,connectedComponentIn_eq_image (MatrixGroup.one_mem _)]
  exact isClosed_connectedComponent.isCompact.image continuous_subtypeVal

theorem connected_mem (h : A ∈ connected G T) : A ∈ operators (K G) ∧ fixesT T A :=
  mem_group.mp (principal_sub _ h)

theorem connected_adj (h : A ∈ connected G T) : A† ∈ connected G T := by
  obtain ⟨a,k,rfl⟩ := principal_sub _ h
  rw [k.1.2]
  exact principal_inv h

theorem rot_flow (k : B† = -B) (X : V →L[ℝ] V) (t : ℝ) :
    rot (flow B t) X = turn B X t := by
  rw [rot_eq,adj_flow,k,show flow (-B) t = flow B (-t) by
    rw [flow,flow,smul_neg,neg_smul]]
  rfl

theorem connected_flow (c : ClosedGroup G) (B : skewCentraliser G T) (t : ℝ) :
    flow B.val t ∈ connected G T := by
  apply flow_connected
  intro s
  refine mem_group.mpr ⟨c.closed_K.line B.property.2 s,fun H => ?_⟩
  rw [rot_flow (c.skew_iff.mp B.property.2).2]
  exact Strings.fixed ((mem_neutral.mp B.property.1).2 _ H.property) s

end QINilpotent.PaperII.DoubleWall
