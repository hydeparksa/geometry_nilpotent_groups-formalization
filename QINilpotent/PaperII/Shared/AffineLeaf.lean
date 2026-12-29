module

public import QINilpotent.PaperII.Shared.ShiftDerivatives

/-! Second case of Paper II §2, red:shift. On a given horizontal line
in a leaf, affineness of the projected map gives a slope. The displacement
bound forces this slope to be that of the projected input. -/
@[expose] public section
namespace QINilpotent.PaperII
open Metric NNReal

variable {G L V W : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}
    {E : Submodule ℝ V} {K J : ℝ≥0} {B : G ≃ G} {b : G} {j : ℕ}

theorem bounded_slope {w d : W} {C : ℝ} (h : ∀ t : ℝ, ‖w + t • d‖ ≤ C) : d = 0 := by
  by_contra hd
  have hp := norm_pos_iff.mpr hd
  obtain ⟨n,hn⟩ := exists_nat_gt (C / ‖d‖ + ‖w‖ / ‖d‖)
  rw [← add_div, div_lt_iff₀ hp] at hn
  have le := norm_sub_le (w + (n : ℝ) • d) w
  rw [add_sub_cancel_left, norm_smul, Real.norm_natCast] at le
  exact hn.not_ge (le.trans (add_le_add_left (h _) _))

variable [IsIsometricSMul G G] [LocallyCompactSpace G]

/-- comm is the first-coordinate consequence of the induction for
higher commutators. This is the only use of it in the leaf argument. -/
theorem projected_bound (hf : LipschitzWith K B)
    (comm : ∀ y, P.p (B (b*y)) = P.p (B (y*b))) (A : V →L[ℝ] W) :
    ∃ C : ℝ, ∀ x, ‖A (displacement P B b x)‖ ≤ C := by
  obtain ⟨M,hM⟩ := P.proj_lip
  let k := ‖A‖₊ * (M*K)
  have lip : LipschitzWith k (A ∘ P.p ∘ B) := A.lipschitzWith.comp (hM.comp hf)
  refine ⟨(k : ℝ) * dist b 1, fun x => ?_⟩
  obtain ⟨y,rfl⟩ := B.surjective x
  have bd := lip.dist_le_mul (y*b) (y*1)
  rw [dist_mul_left, mul_one] at bd
  rw [displacement,shift,Equiv.symm_apply_apply,comm,map_sub,← dist_eq_norm]
  exact bd

variable [IsTopologicalGroup G] (T : Triangular e)

include T in
theorem affine_projection_zero (hr : respects B (P.I E)) (hb : b ∈ P.I E)
    (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm) (hj : 2 ≤ j) (hs : powerScale D j b)
    (comm : ∀ y, P.p (B (b*y)) = P.p (B (y*b))) (A : V →L[ℝ] W)
    (aff : ∀ x v, v ∈ E → ∃ d : W, ∀ t : ℝ,
      A (P.p (shift B b (x * P.lift (t • v)))) = A (P.p (shift B b x)) + t • d)
    (x : G) : A (displacement P B b x) = 0 := by
  have : (P.I E).Normal := (Subgroup.normalClosure _).is_normal_topologicalClosure
  apply projection_zero P hr hb hf hj hs A _ x
  obtain ⟨M,hM⟩ := P.proj_lip
  have lip := A.lipschitzWith.comp
    ((hM.comp (hf.comp ((isometry_mul_left b).lipschitzWith.comp hi))).sub hM)
  apply scalar_normal T (f := fun z => A (displacement P B b z)) lip
  obtain ⟨C,hC⟩ := projected_bound hf comm A
  intro v hv t g
  obtain ⟨d,hd⟩ := aff g v hv
  have eq (s : ℝ) : A (displacement P B b (g * P.lift (s • v))) =
      A (displacement P B b g) + s • (d - A v) := by
    rw [displacement, displacement, map_sub, hd, P.add, Horizontal.lift, P.proj,
      map_add, map_smul, map_sub, smul_sub]
    abel
  have zero : d - A v = 0 := bounded_slope (w := A (displacement P B b g)) (C := C)
    fun s => by rw [← eq]; exact hC _
  rw [eq, zero, smul_zero, add_zero]

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (R : Triple V Z)

include T in
theorem second_case [FiniteDimensional ℝ V] (hr : respects B (P.I E)) (hb : b ∈ P.I E)
    (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm) (hj : 2 ≤ j) (hs : powerScale D j b)
    (comm : ∀ y, P.p (B (b*y)) = P.p (B (y*b)))
    (aff : ∀ x v, v ∈ E → ∃ d : V ⧸ R.restricted E, ∀ t : ℝ,
      (R.restricted E).mkQL (P.p (shift B b (x * P.lift (t • v)))) =
        (R.restricted E).mkQL (P.p (shift B b x)) + t • d)
    (x : G) : displacement P B b x ∈ R.restricted E := by
  have : IsClosed (R.restricted E : Set V) := (R.restricted E).isClosed_of_finiteDimensional
  apply (Submodule.Quotient.mk_eq_zero _).mp
  exact affine_projection_zero T hr hb hf hi hj hs comm (R.restricted E).mkQL aff x

end QINilpotent.PaperII
