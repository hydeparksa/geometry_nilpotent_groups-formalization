module

public import QINilpotent.PaperII.HighestGraph.Equivalence

/-! The equivalence preserves the highest vector and the actions of lowerings, raisings and the normalised coroot. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering WallVolume

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {E : Type*} [LieRing E] [LieAlgebra ℝ E]
    {P : PeriodicModel.Pair ℝ E} {q : ℝ} {a b : E}
namespace Frame
variable (f : Frame P U q) (d : Data M D α U) (h : Summit M D μ x) (t : μ (coroot α) = q)

noncomputable def equiv : V ≃ₗ[ℝ] P.P :=
  LinearEquiv.ofBijective (f.model d h t) (f.bijective d h t)

theorem top : (f.equiv d h t x).val = f.p := f.intertwines d h t (f.start d)

theorem lower (u : U) (y : V) :
    (f.equiv d h t (d.lower u y)).val = ⁅f.F u,(f.equiv d h t y).val⁆ :=
  f.intertwines d h t (f.down d u (f.model_graph d h t y))

theorem raise (u : U) (y : V) :
    (f.equiv d h t (((d.lower u)†) y)).val = ⁅f.R u,(f.equiv d h t y).val⁆ :=
  f.intertwines d h t (f.up d h t u (f.model_graph d h t y))

theorem mixed_action (u v : U) (y : V) :
    (f.equiv d h t (br ((d.lower u)†) (d.lower v) y)).val =
      ⁅⁅f.R u,f.F v⁆,(f.equiv d h t y).val⁆ :=
  f.intertwines d h t (f.middle d h t u v (f.model_graph d h t y))

theorem height (e : ‖u‖ = 1) (y : V) :
    (f.equiv d h t ((coroot α).val y)).val = ⁅⁅f.R u,f.F u⁆,(f.equiv d h t y).val⁆ := by
  have g := f.mixed_action d h t u u y
  rwa [commutator d.toChamber d.ne (d.member u),d.inner,real_inner_self_eq_norm_sq,e,
    one_pow,one_smul] at g

theorem realised (m : a ∈ P.k) : ∃ A ∈ alg M, ∀ y : V,
    (f.equiv d h t (A y)).val = ⁅a,(f.equiv d h t y).val⁆ := by
  obtain ⟨A,b,l⟩ := f.action d h t m
  exact ⟨A,b,fun y => f.intertwines d h t (l _ _ (f.model_graph d h t y))⟩

theorem transport (c : Based M D μ α A) (B : Module.End ℝ E)
    (p : B f.p = f.p)
    (l : ∀ u a, B ⁅f.F u,a⁆ = ⁅f.F (d.change A u),B a⁆) (y : V) :
    (f.equiv d h t (A y)).val = B (f.equiv d h t y).val := by
  have r : y ∈ Submodule.span ℝ (vectors M μ (nodes M D)) := by rw [h.words]; trivial
  induction r using Submodule.span_induction with
  | mem z g =>
    obtain ⟨β,w⟩ := g
    induction w with
    | start r =>
      rw [c.top _ r]
      obtain ⟨s,rfl⟩ := h.scalar r
      rw [map_smul,Submodule.coe_smul,map_smul,f.top,p]
    | @lower ν z γ X _ a b ih =>
      have u : γ ∈ positive M D := a.1
      rw [d.single,Set.mem_singleton_iff] at u
      rw [u,← d.range] at b
      obtain ⟨v,rfl⟩ := b
      rw [d.cross c.chamber,f.lower,f.lower,ih,l]
  | zero => simp
  | add _ _ _ _ i j => rw [map_add,map_add,map_add,Submodule.coe_add,Submodule.coe_add,map_add,i,j]
  | smul _ _ _ i => rw [map_smul,map_smul,map_smul,Submodule.coe_smul,Submodule.coe_smul,map_smul,i]

end Frame

end QINilpotent.PaperII.RankOne
