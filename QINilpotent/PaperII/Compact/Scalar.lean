module

public import QINilpotent.PaperII.Compact.Orthogonal
public import QINilpotent.PaperII.Compact.Determinant

/-! The scalar compact case of red:compact. The volume and trace
test is coercive on the whole positive component with constant one. -/
@[expose] public section
namespace QINilpotent.PaperII.CompactCase
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Centre
open scoped RealInnerProductSpace InnerProduct ContDiff

open Two Cartan Energy MeasureTheory Measure
variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {T : Submodule ℝ (V →L[ℝ] V)} {α β : T →ₗ[ℝ] ℝ}

omit [FiniteDimensional ℝ V] in
theorem dimension_two (nz : ∃ x y z, H.tensor.T x y z ≠ 0) : 2 ≤ H.dimension := by
  obtain ⟨x,y,z,h⟩ := nz
  rw [H.tensor_eval] at h
  have li : LinearIndependent ℝ ![i y,i z] := by
    refine linearIndependent_fin2.mpr ⟨?_,?_⟩
    · change i z ≠ 0
      rintro t
      exact h (by rw [t,map_zero,map_zero])
    intro s f
    change s • i z = i y at f
    exact h (by rw [← f,map_smul,smul_apply,ExpChart.ad_self H.smooth,smul_zero,map_zero])
  have d : 2 ≤ finrank ℝ L := by simpa using li.fintype_card_le_finrank
  rw [← H.dimension_sum]
  refine d.trans ?_
  rw [finrank_eq_card_basis H.adapted]
  simpa using (Finset.sum_le_sum (s := Finset.univ) (f := fun _ : H.Index => 1)
    (g := fun j => j.1.val+1) fun _ _ => Nat.succ_pos _)

noncomputable def scalarTest (H : Stratified e D i c) (A : L →L[ℝ] L) :=
  (finrank ℝ V:ℝ)*(A.det-1) - H.dimension*(Character.trace H A - finrank ℝ V)

theorem scalar_tests (z : SymmetricCentre (fullGroup H.horizontal) T)
    (h : CompactDerived (fullGroup H.horizontal)) (one : ∀ X ∈ T, ∃ r : ℝ, X = r • 1)
    (d : 2 ≤ H.dimension) :
    HasTests H (stdOrthonormalBasis ℝ V).toBasis ⊥ (fullGroup H.horizontal) := by
  apply Eventually.of_forall
  intro m
  refine ⟨scalarTest H,?_,?_,1,one_pos,?_⟩
  · exact Character.test_sub
      ((Character.test_sub (Character.det_test H) (.const 1)).smul (finrank ℝ V))
      ((Character.test_sub (Character.trace_test H) (.const (finrank ℝ V))).smul H.dimension)
  · change scalarTest H 1 = 0
    rw [scalarTest,full_one,Character.trace_eq (Homology.identity H)]
    have t : LinearMap.trace ℝ V (1 : V ≃ₗ[ℝ] V).toLinearMap = finrank ℝ V :=
      LinearMap.trace_id ℝ V
    rw [t]
    ring
  intro a ma _ A p q
  obtain ⟨b,hb,s,hs,k⟩ := scaled z h one ma
  rw [one_mul,scalarTest,Character.trace_eq p,scaled_det p q hb hs k]
  exact scalar_bound _ hb hs.le k d

variable [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [SecondCountableTopology G]

theorem scalar_affine (z : SymmetricCentre (fullGroup H.horizontal) T)
    (h : CompactDerived (fullGroup H.horizontal)) (one : ∀ X ∈ T, ∃ r : ℝ, X = r • 1)
    (f : H.tensor.first = ⊥) (nz : ∃ x y z, H.tensor.T x y z ≠ 0)
    (μ : Measure G) [IsHaarMeasure μ] : globalAffinity D :=
  Decay.red_energy H μ _ ⊥ f Two.no_rank (scalar_tests z h one (dimension_two nz))

end QINilpotent.PaperII.CompactCase
