module

public import QINilpotent.PaperII.PlaneLaw.Conclusion

/-! Transfer of the plane law through the common limit in degrees one and top. -/
@[expose] public section
namespace QINilpotent.PaperII.PlaneTest
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open MatrixGroup Variation Adapted Orbit
open GenericFrame OrbitForms WeakMinor GraphLimit
open MeasureTheory.Measure (IsHaarMeasure)

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {J : Subgroup (V ≃ₗ[ℝ] V)} {R S B : Submodule ℝ V} {d : ℕ}
    {L : E →L[ℝ] V} {P A C : V →L[ℝ] V}

omit [FiniteDimensional ℝ E] in
theorem lies_iff : L.toLinearMap.range ≤ S ↔ Lies (0 : S →L[ℝ] Sᗮ) 1 L := by
  constructor
  · intro h x
    change Sᗮ.orthogonalProjectionOnto (L x) = 0
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff,Submodule.orthogonal_orthogonal]
    exact h ⟨x,rfl⟩
  rintro h _ ⟨x,rfl⟩
  have t : Sᗮ.orthogonalProjectionOnto (L x) = 0 := h x
  rw [Submodule.orthogonalProjectionOnto_eq_zero_iff,Submodule.orthogonal_orthogonal] at t
  exact t

variable [MeasurableSpace E] {ν : Measure E} {f g : E → V}

omit [FiniteDimensional ℝ E] in
theorem transfer_plane (p : WeakMinor.null ν f 1 ≤ WeakMinor.null ν g 1)
    (h : ∀ᵐ z ∂ν, plane f z = S) : ∀ᵐ z ∂ν, plane g z ≤ S :=
  (GraphLimit.transfer p (h.mono fun _ e => lies_iff.mp e.le)).mono fun _ m => lies_iff.mpr m

omit [FiniteDimensional ℝ E] in
theorem limit_plane (p : WeakMinor.null ν g (finrank ℝ E) ≠ ⊤)
    (a : ∀ᵐ z ∂ν, plane g z ≤ S) (b : ∀ᵐ z ∂ν, plane g z ≤ R)
    (m : finrank ℝ S = finrank ℝ E) (n : finrank ℝ R = finrank ℝ E) : S = R := by
  by_contra e
  apply p
  apply top_unique
  intro α _
  apply mem_null.mpr
  filter_upwards [a,b] with z u v w
  have s : finrank ℝ (plane g z) < finrank ℝ E := by
    by_contra! h
    exact e ((Submodule.eq_of_le_of_finrank_le u (m.le.trans h)).symm.trans
      (Submodule.eq_of_le_of_finrank_le v (n.le.trans h)))
  exact rank_zero s (fun _ => α) w

end QINilpotent.PaperII.PlaneTest
