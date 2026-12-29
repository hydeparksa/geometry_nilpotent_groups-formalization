module

public import QINilpotent.PaperII.FaceWedge.Cycle

/-! Coordinatewise parity gives precisely the two parity hypotheses of the sign test. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule
open Cut WallClass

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

omit [DecidableEq ι] in
theorem volume_parity (d : Listing (fullGroup H.horizontal) Y μ ι) (h : 0 ≤ a)
    (k : ∀ i, Even (a i)) : EvenLoss (Set.range d.root) (d.loss a) ∧ Even (a none).toNat := by
  choose v hv using k
  have t : 0 ≤ v := by
    intro j
    have g : 0 ≤ a j := h j
    change 0 ≤ v j
    have := hv j
    omega
  have l : d.loss a = d.loss v + d.loss v := by
    have w := d.add v v
    rw [show v+v = a from funext (fun j => (hv j).symm),Listing.character,
      Listing.character,sub_add_sub_comm,← add_smul,hv none,Int.cast_add] at w
    exact sub_right_inj.mp w
  exact ⟨⟨d.loss v,d.loss_mem t,l⟩,⟨(v none).toNat,by rw [hv none]; omega⟩⟩

namespace Selection
variable {s₀ : Spectrum d m} (v₀ : Selection s₀ p F₀)
include v₀

theorem positive (r : 0 < p.slope) : 0 < finrank ℝ (d.plus p) := by
  rw [v₀.size]
  exact Finset.card_pos.mpr ⟨Serre.unit none,(v₀.mem _).mpr ⟨s₀.origin,by
    simp [Ramp.score,Serre.unit,r]⟩⟩

end Selection

end QINilpotent.PaperII.Higher
