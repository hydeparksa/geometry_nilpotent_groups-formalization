module

public import QINilpotent.PaperII.Pairs.Plane

/-! Two pairs with a common endpoint have proportional
brackets. Distinct pairs commute, so all pair brackets commute
with one another. -/
@[expose] public section
namespace QINilpotent.PaperII.Pairs
open Module Filter Topology Set Metric Variation Adapted Homology Retract MatrixGroup Roots Orbit Centre CompactCase
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {T : Submodule ℝ (V →L[ℝ] V)} {α β : T →ₗ[ℝ] ℝ}
    {γ δ σ τ : T →ₗ[ℝ] ℝ} {Y Z : T} {x y u v w : V} {z : L}
    {S R : Set (T →ₗ[ℝ] ℝ)} {E : Submodule ℝ V} {M U : Submodule ℝ L}

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ L] in
theorem partners (eq : α + β = γ + δ) :
    γ ∈ ({α,β} : Set _) ↔ δ ∈ ({α,β} : Set _) := by
  constructor
  · rintro (rfl|rfl)
    · exact Or.inr (add_left_cancel eq.symm)
    · exact Or.inl (add_left_cancel (eq.symm.trans (add_comm _ _)))
  · rintro (rfl|rfl)
    · exact Or.inr (add_right_cancel (eq.symm.trans (add_comm _ _)))
    · exact Or.inl (add_right_cancel eq.symm)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ L] in
theorem Pair.off (h : Pair e i α β x y) (m : Matching e i σ) (H : Stratified e D i c)
    (g : γ ∉ ({α,β} : Set _)) (hv : v ∈ hSpace T γ) :
    e.ad (i v) (e.ad (i x) (i y)) = 0 := by
  obtain ⟨a,b⟩ := h.cross m g hv
  rw [ExpChart.ad_leibniz H.smooth,a,b,map_zero,map_zero]
  simp

theorem Pair.commute (h : Pair e i α β x y) (k : Pair e i γ δ u v)
    (l : CompactCase.Lines H T) (m : Matching e i σ) :
    e.ad (e.ad (i x) (i y)) (e.ad (i u) (i v)) = 0 := by
  have t := partners ((m h.edge).trans (m k.edge).symm)
  by_cases g : γ ∈ ({α,β} : Set _)
  · have w := h.bracket l (in_face g k.left) (in_face (t.mp g) k.right)
    obtain ⟨s,eq⟩ := Submodule.mem_span_singleton.mp w
    rw [← eq,map_smul,ExpChart.ad_self H.smooth,smul_zero]
  have z (x y : L) (hx : e.ad y x = 0) : e.ad x y = 0 := by
    rw [ExpChart.ad_skew H.smooth,hx,neg_zero]
  rw [ExpChart.ad_leibniz H.smooth,z _ _ (h.off m H g k.left),
    z _ _ (h.off m H (mt t.mpr g) k.right)]
  simp

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ L] in
theorem Pair.away (h : Pair e i α β x y) (k : Pair e i γ δ u v)
    (g : γ ∉ ({α,β} : Set _)) (m : Matching e i σ) (H : Stratified e D i c)
    (hw : w ∈ faceSpace {α,β}) : e.ad (i w) (e.ad (i u) (i v)) = 0 := by
  have f : δ ∉ ({α,β} : Set _) := mt (partners ((m h.edge).trans (m k.edge).symm)).mpr g
  refine face_induction (motive := fun z => e.ad (i z) (e.ad (i u) (i v)) = 0) hw ?_
    (by simp) ?_
  · intro τ a z hz
    refine k.off m H ?_ hz
    rintro (rfl|rfl)
    · exact g a
    · exact f a
  · intro r s p q; rw [map_add,map_add e.ad,add_apply,p,q,zero_add]

end QINilpotent.PaperII.Pairs
