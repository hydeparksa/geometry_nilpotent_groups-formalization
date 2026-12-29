module

public import QINilpotent.PaperII.Weak.Contact
public import QINilpotent.PaperII.Weak.Liouville
public import QINilpotent.PaperII.Shared.Irreducibility

/-! Paper II §2, red:minimal. The linear contact system implies the
polynomial criterion. In fact only the first power of the dilation
parameter is required. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module MeasureTheory Measure NNReal Weak

variable {G L V Z : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}
    {R : Triple V Z} {u : G → V}

theorem rays_of_increments (gen : generates P) (hu : Continuous u)
    (inc : ∀ v x, u (x * P.lift v) - u x = u (P.lift v) - u 1) :
    polynomialRays D u := by
  have line (v : V) (r : ℝ) :
      u (P.lift (r • v)) - u 1 = r • (u (P.lift v) - u 1) := by
    let f := fun t : ℝ => u (P.lift (t • v)) - u 1
    have hc : Continuous f :=
      (hu.comp (e.exp.continuous.comp
        (P.incl.continuous_of_finiteDimensional.comp (continuous_id.smul continuous_const)))).sub
        continuous_const
    have ha (s t : ℝ) : f (s+t) = f s + f t := by
      have prod : P.lift ((s+t) • v) = P.lift (s • v) * P.lift (t • v) := by
        simp only [Horizontal.lift,map_smul,e.line]
      unfold f
      rw [prod,← inc (t • v) (P.lift (s • v))]
      abel
    simpa only [f,one_smul] using real_parameter hc ha r
  intro x
  refine ⟨1,fun _ => u x - u 1,fun r hr => ?_⟩
  let g := fun y => u (D.δ r y) - r • u y
  have inv (v : V) (y : G) : g (y * P.lift v) = g y := by
    have dil : D.δ r (P.lift v) = P.lift (r • v) := P.dilate hr _
    unfold g
    rw [map_mul,dil,sub_eq_sub_iff_sub_eq_sub,inc,← smul_sub,inc,line]
  have eq := gen.constant inv x
  simp only [g,map_one] at eq
  simpa only [Finset.sum_range_one,zero_add,pow_one,smul_sub] using
    sub_eq_sub_iff_sub_eq_sub.mp eq

variable [IsIsometricSMul G G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    {T : Triangular e}

theorem polynomial_criterion (law : smoothLaw e) (T : Triangular e) (gen : generates P) :
    polynomialCriterion P R := by
  rintro h u w z ⟨k,hu⟩ hw hz sys
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  have : LocallyCompactSpace L := e.exp.isClosedEmbedding.locallyCompactSpace
  have : FiniteDimensional ℝ L := .of_locallyCompactSpace ℝ
  obtain ⟨m,hm⟩ := contact_killed hu.continuous hw hz (haar : Measure G).inv law T h sys
  apply rays_of_increments gen hu.continuous
  intro v x
  apply Module.eval_apply_injective ℝ
  apply LinearMap.ext
  intro l
  change l _ = l _
  rw [map_sub,map_sub]
  exact constant_increment (f := coordinates hu.continuous l) gen
    (l.toContinuousLinearMap.lipschitzWith.comp hu) (hm l) v x

variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] {μ : Measure G}
    [IsHaarMeasure μ] {B : G ≃ G} {K J : ℝ≥0} {E : Submodule ℝ V}

theorem Truncation.irreducible (U : Truncation P R) (M : Grading T D) (law : smoothLaw e)
    (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (one : B 1 = 1) (hs : R.first = ⊥) (gen : generates P) (lower : lowerQuotients P R)
    (ha : ∀ᵐ x ∂μ, ∃ g : V ≃ₗ[ℝ] V, blockAt P B x g.toLinearMap ∧ E.map g.toLinearMap = E ∧
       ∃ k : Z ≃ₗ[ℝ] Z, ∀ u v w, R.T (g u) (g v) (g w) = k (R.T u v w))
    (id : blockAt P B 1 LinearMap.id) (nontrivial : ∃ x, B x ≠ x) :
    E = ⊥ ∨ E = ⊤ :=
  U.irreducible_of_criterion M hf hi one hs gen lower
    (polynomial_criterion law T gen) ha id nontrivial

end QINilpotent.PaperII
