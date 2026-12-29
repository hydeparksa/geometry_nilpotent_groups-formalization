module

public import QINilpotent.PaperII.DerivedSplit.Diagonal

/-! The symmetric centre acts by scalars, so restriction to the derived torus preserves every occurring horizontal weight space. -/
@[expose] public section
namespace QINilpotent.PaperII.DerivedSplit
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge SimpleRoots
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}

theorem scalar (g : Generated G D μ) : ScalarCentre G := by
  intro X hx
  let Z : T := ⟨X,g.torus.central g.closed g.polar hx⟩
  let E := LinearMap.ker (X.toLinearMap - μ Z • LinearMap.id)
  have f (x : V) : x ∈ E ↔ X x = μ Z • x := by
    change X x - μ Z • x = 0 ↔ _
    exact sub_eq_zero
  have t : Orbit.cyclic G (hSpace T μ) ≤ E := by
    refine simple_suffices g.toChamber g.highest
      (fun x m => (f x).mpr (mem_hSpace.mp m Z)) ?_
    intro α _ Y y x e
    have z := ((mem_centre (closed_alg g.closed) (stable_alg g.closed g.polar)).mp hx.1).2 Y y.1
    rw [f,apply_br z,(f x).mp e,map_smul]
    exact add_zero _
  rw [g.spans] at t
  exact ⟨μ Z,ContinuousLinearMap.ext fun x => (f x).mp (t trivial)⟩

noncomputable abbrev subtorus (G : Subgroup (V ≃ₗ[ℝ] V)) (T : Submodule ℝ (V →L[ℝ] V)) :=
  T ⊓ derived (alg G)

noncomputable def restrictWeight (G : Subgroup (V ≃ₗ[ℝ] V)) (μ : T →ₗ[ℝ] ℝ) :
    subtorus G T →ₗ[ℝ] ℝ := μ.comp (Submodule.inclusion inf_le_left)

theorem same_weight (g : Generated G D μ) (h : ν ∈ hWeights T) :
    hSpace (subtorus G T) (restrictWeight G ν) = hSpace T ν := by
  refine le_antisymm ?_ (fun _ hx => mem_hSpace.mpr (fun Z : subtorus G T => mem_hSpace.mp hx ⟨Z.val,Z.property.1⟩))
  intro x hx
  apply mem_hSpace.mpr
  intro H
  obtain ⟨A,u,B,v,e⟩ := Submodule.mem_sup.mp ((g.torus.split g.closed g.polar).ge H.property)
  let Y : T := ⟨A,g.torus.central g.closed g.polar u⟩
  let Z : T := ⟨B,v.1⟩
  obtain ⟨s,w⟩ := scalar g A u
  have eq : H = Y + Z := (Subtype.ext e).symm
  have t : B x = ν Z • x := mem_hSpace.mp hx ⟨B,v⟩
  rw [eq,map_add,scalar_value (H := Y) w h,add_smul]
  change A x + B x = _
  rw [t,w]
  rfl

end QINilpotent.PaperII.DerivedSplit
