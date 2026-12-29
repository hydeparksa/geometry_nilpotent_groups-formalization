module

public import QINilpotent.PaperII.FaceCut.Volume

/-! The volume has multidegree equal to the sum of its factors, independently of the order of the basis. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule
open Cut



def total {ι : Type*} (F₀ : Finset (Option ι → ℤ)) := ∑ a ∈ F₀, a

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A : V →L[ℝ] V} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {J I : Set (T →ₗ[ℝ] ℝ)}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {C : Chain L n} {N : Submodule ℝ L}
    {ι : Type*} [DecidableEq ι] [Fintype ι] {d : Listing (fullGroup H.horizontal) Y μ ι}
    {a₀ : Option ι → ℤ} {m : Model H W}
    {r₁ r₂ : List ι} {a b : Option ι → ℤ} {o l : ι} {z w : W} {P : Submodule ℝ W}
    {p : Ramp ι} {F₀ : Finset (Option ι → ℤ)}
    {s₀ : Spectrum d m}
namespace Selection
variable (v₀ : Selection s₀ p F₀)
include v₀

theorem order : ((total F₀) none).toNat = ∑ a : F₀, (a.val none).toNat := by
  have eq : total F₀ = ∑ a : F₀, a.val := (Finset.sum_attach F₀ (fun a => a)).symm
  have f : total F₀ none = ↑(∑ a : F₀, (a.val none).toNat) := by
    rw [eq,Finset.sum_apply,Nat.cast_sum]
    exact Finset.sum_congr rfl fun a _ => (Int.toNat_of_nonneg (v₀.active a).1.le).symm
  rw [f,Int.toNat_natCast]

theorem graded (hr : 0 < r) :
    Scales (d.plus p) (D.linear e r) (r^((total F₀) none).toNat) := by
  obtain ⟨b,h⟩ := v₀.basis
  rw [v₀.order,← Finset.prod_pow_eq_pow_sum]
  exact Scales.diagonal b _ fun a => s₀.graded_scalar (v₀.active a).1 (h a) hr

theorem torus (Z : T) : Scales (d.plus p) (extend H (flow Z.val 1))
    (Real.exp (d.character (total F₀) Z)) := by
  obtain ⟨b,h⟩ := v₀.basis
  let f : (Option ι → ℤ) →+ ℝ :=
    { toFun := fun a => d.character a Z
      map_zero' := by simp [Listing.character,Listing.loss,Listing.combination]
      map_add' := fun a b => by rw [d.add,LinearMap.add_apply] }
  have eq : total F₀ = ∑ a : F₀, a.val := (Finset.sum_attach F₀ (fun a => a)).symm
  change Scales _ _ (Real.exp (f (total F₀)))
  rw [eq,map_sum,Real.exp_sum]
  exact Scales.diagonal b _ fun a => s₀.torus_scalar (v₀.active a).1 (h a) Z

end Selection

end QINilpotent.PaperII.Higher
