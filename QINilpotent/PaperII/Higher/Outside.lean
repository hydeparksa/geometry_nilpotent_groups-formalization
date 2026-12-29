module

public import QINilpotent.PaperII.Higher.Homology

/-! Choose the exposing direction in the derived algebra. It has strictly positive top weight for a proper face. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S J I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {r : ℝ}
    {b : ℕ}

namespace Frame
variable (f : Frame M D μ x)
include f

theorem central_node (h : H.val ∈ centre (alg M)) (a : α ∈ nodes M D) : α H = 0 := by
  obtain ⟨X,p,n⟩ := mem_adjointWeights.mp a.1.2
  have t := ((mem_centre (closed_alg f.closed) (stable_alg f.closed f.polar)).mp h).2 X p.1
  have g := p.2 H
  rw [t,LinearMap.neg_apply,neg_smul] at g
  exact (smul_eq_zero.mp (neg_eq_zero.mp g.symm)).resolve_right n

theorem derived_outside (a : J ⊆ nodes M D) :
    ∃ Z : T, Outside M D J Z ∧ Z.val ∈ derived (alg M) := by
  obtain ⟨H,d⟩ := outside f.toChamber a
  obtain ⟨A,u,B,v,e⟩ := Submodule.mem_sup.mp ((f.torus.split f.closed f.polar).ge H.property)
  let Y : T := ⟨A,f.torus.central f.closed f.polar u⟩
  let Z : T := ⟨B,v.1⟩
  have eq : H = Y + Z := (Subtype.ext e).symm
  have k (α : T →ₗ[ℝ] ℝ) (b : α ∈ nodes M D) : α H = α Z := by
    rw [eq,map_add,f.central_node (H := Y) u.1 b,zero_add]
  exact ⟨Z,⟨fun α m => (k α (a m)).symm.trans (d.vanish α m),
    fun α m t => (k α m).symm.trans (d.unit α m t)⟩,v.2⟩

theorem proper_positive (a : J ⊆ nodes M D) (p : piece μ J ≠ ⊤) :
    ∃ Z : T, Outside M D J Z ∧ Z.val ∈ derived (alg M) ∧ 0 < μ Z := by
  obtain ⟨Z,d,v⟩ := f.derived_outside a
  have n : Z.val ≠ 0 := by
    intro w
    have e : Z = 0 := Subtype.ext w
    apply p
    have t : nodes M D ⊆ J := by
      intro α b
      by_contra l
      exact zero_ne_one (by simpa [e] using d.unit α b l : (0:ℝ) = 1)
    rw [Subset.antisymm a t,f.whole]
  obtain ⟨ν,b,h⟩ := positive_weight f.torus v n
  exact ⟨Z,d,v,h.trans_le ((f.exposes d).bound _ b)⟩

theorem coroot_derived (a : α ∈ nodes M D) :
    (coroot α).val ∈ derived (alg M) := by
  obtain ⟨X,h,n⟩ := mem_adjointWeights.mp a.1.2
  exact Submodule.smul_mem _ (factor α)⁻¹ (sharp_derived f.torus f.closed f.polar h n)

end Frame

end QINilpotent.PaperII.Higher
