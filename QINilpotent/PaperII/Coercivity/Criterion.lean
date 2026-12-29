module

public import QINilpotent.PaperII.Coercivity.Horizontal
public import QINilpotent.PaperII.Decay.Criterion
public import QINilpotent.Common.Equivariance

/-! The detected factor supplies the subspace and all the tests of
red:normalenergy. The non-zero triple bracket is the step assumption
in the formulation with an upper bound on the step. -/
@[expose] public section
namespace QINilpotent.PaperII.Coercivity
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Homology Detection Cartan
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {M : Subgroup (V ≃ₗ[ℝ] V)} {m : ℝ} {f g : (V ≃ₗ[ℝ] V) → ℝ}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {ρ : Rep (fullGroup H.horizontal) W} {v w : W} {ℓ : Dual ℝ W}
    {X Y : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)}

theorem first_zero (H : Stratified e D i c) (hi : Adapted.Irreducible (fullGroup H.horizontal))
    (nz : ∃ x y z, H.tensor.T x y z ≠ 0) : H.tensor.first = ⊥ := by
  have inv : ∀ a ∈ fullGroup H.horizontal,
      H.tensor.first.map a.toLinearMap = H.tensor.first := by
    rintro a ⟨U,hu,h⟩
    obtain ⟨_,k,q⟩ := H.tensor_equiv (A := U.toMonoidHom) (a := a.toLinearMap) hu.cont U.injective h
    apply push_eq ((mem_operators (G := fullGroup H.horizontal) (a := a)).mpr ⟨U,hu,h⟩)
    exact fun x m => (H.tensor.first_iff a k q x).mpr m
  rcases hi _ inv with d|d
  · exact d
  obtain ⟨x,y,z,m⟩ := nz
  exact (m ((H.tensor.mem_first.mp (show x ∈ H.tensor.first by rw [d]; trivial)) y z)).elim

theorem has_tests (s : NormalBetween (fullGroup H.horizontal) M) (h : Witness ρ M v ℓ)
    (t : Tested H ρ) (p : PolarGroup (fullGroup H.horizontal)) {ι : Type*} [Fintype ι]
    (b : Basis ι ℝ V) : HasTests H b (matrices b (factor ρ v)) M := by
  apply Eventually.of_forall
  intro m
  obtain ⟨P,k,z,d⟩ := projected_control s h t m p b
  refine ⟨P,k,z,1,one_pos,?_⟩
  intro a ma u A x _
  change ‖Energy.normalPart b (matrices b (factor ρ v)) (operator a - 1)‖^2 ≤ 1 * P A
  rw [normal_sub,one_mul]
  exact d a ma u A x

theorem contains_component (s : NormalBetween (fullGroup H.horizontal) M) :
    ContainsComponent H M := fun _ _ h => s.lower h

open MeasureTheory Measure Energy

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
include μ

theorem detected (p : PolarGroup (fullGroup H.horizontal)) (hi : Adapted.Irreducible (fullGroup H.horizontal))
    (nz : ∃ x y z, H.tensor.T x y z ≠ 0) (s : NormalBetween (fullGroup H.horizontal) M)
    (t : Tested H ρ) (d : Detects ρ M) : constrainedRigidity μ H.horizontal M := by
  obtain ⟨v,f,h⟩ := d.witness (closed_full H) p s.toIntermediate
  let b := Module.finBasis ℝ V
  exact Decay.rigidity H μ b _ (first_zero H hi nz) (h.no_rank_one b (closed_full H) p hi)
    (contains_component s) (has_tests s h t p b)

end QINilpotent.PaperII.Coercivity
