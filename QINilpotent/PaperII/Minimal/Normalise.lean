module

public import QINilpotent.PaperII.Minimal.Essential
public import QINilpotent.PaperII.Minimal.Irreducible

/-! Paper II §2, red:minimal. Recentring and postcomposing with the
inverse graded differential give a map fixing the identity, whose
identity block is both attained there and in the essential range. -/
@[expose] public section
namespace QINilpotent.PaperII
open MeasureTheory Measure NNReal

variable {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}
    {x : G} {F U : G → G} {B : G ≃ G} {K J : ℝ≥0}
    {a b : V →ₗ[ℝ] V}
    {A : G ≃* G}

def normalise (B : G ≃ G) (x : G) (A : G ≃* G) : G ≃ G :=
  (((Equiv.mulLeft x).trans B).trans (Equiv.mulLeft (B x)⁻¹)).trans A.symm.toEquiv

omit [MetricSpace G] in
theorem normalise_apply (y : G) : normalise B x A y = A.symm ((B x)⁻¹ * B (x*y)) := rfl

omit [MetricSpace G] in
theorem normalise_one : normalise B x A 1 = 1 := by
  rw [normalise_apply,mul_one,inv_mul_cancel,map_one]

theorem normalise_affine (gen : generates P) (lift : ∀ v, A (P.lift v) = P.lift (a v))
    (h : ∀ y, normalise B x A y = y) (y : G) :
    P.p (B y) = P.p (B 1) + a (P.p y) := by
  have eq (z : G) : P.p (B z) = P.p (B x) + a (P.p (x⁻¹*z)) := by
    have e := congrArg A (h (x⁻¹*z))
    rw [normalise_apply,mul_inv_cancel_left,A.apply_symm_apply] at e
    rw [inv_mul_eq_iff_eq_mul.mp e,P.add]
    exact congrArg (P.p (B x) + ·) (gen.project (A := A.toMonoidHom) lift _)
  rw [eq y,eq 1,mul_one,P.add,map_add,add_assoc]

variable [IsIsometricSMul G G]

theorem normalise_lipschitz (lim : limitAt D B x A) (hf : LipschitzWith K B)
    (hi : LipschitzWith J B.symm) :
    LipschitzWith (J*K) (normalise B x A) ∧ LipschitzWith (J*K) (normalise B x A).symm := by
  have l := lim.tangent.lip hf
  have m := (lim.symm hi).tangent.lip hi
  constructor
  · apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [normalise_apply,normalise_apply,NNReal.coe_mul,mul_assoc]
    apply (m.dist_le_mul _ _).trans
    rw [dist_mul_left]
    exact mul_le_mul_of_nonneg_left (by simpa only [dist_mul_left] using hf.dist_le_mul (x*u) (x*v)) J.coe_nonneg
  · apply LipschitzWith.of_dist_le_mul
    intro u v
    change dist (x⁻¹ * B.symm (((B x)⁻¹)⁻¹ * A u)) (x⁻¹ * B.symm (((B x)⁻¹)⁻¹ * A v)) ≤ _
    rw [dist_mul_left,NNReal.coe_mul,mul_assoc]
    apply (hi.dist_le_mul _ _).trans
    rw [dist_mul_left]
    exact mul_le_mul_of_nonneg_left (l.dist_le_mul _ _) J.coe_nonneg

theorem normalise_block {a : V ≃ₗ[ℝ] V} (hi : LipschitzWith J A.symm)
    (gr : ∀ r : ℝ, 0 < r → ∀ u, A (D.δ r u) = D.δ r (A u))
    (lift : ∀ v, A (P.lift v) = P.lift (a v))
    {y : G} (h : blockAt P B y b) :
    blockAt P (normalise B x A) (x⁻¹*y) (a.symm.toLinearMap.comp b) :=
  blockAt.comp (U := A.symm) (F := fun u => (B x)⁻¹ * B (x*u))
    (blockAt.of_graded (A := A.symm.toMonoidHom)
    (inverse_graded gr) (inverse_lift (a := a) lift) _) (h.translated (B x)⁻¹ x) hi

variable [FiniteDimensional ℝ V] [MeasurableSpace G] {μ : Measure G}

structure Normalised (P : Horizontal e D V) (μ : Measure G) (B : G ≃ G) : Prop where
  bilip : ∃ K : ℝ≥0, LipschitzWith K B ∧ LipschitzWith K B.symm
  one : B 1 = 1
  attained : blockAt P B 1 LinearMap.id
  essential : essentialBlock P μ B LinearMap.id
  moved : ∃ x, B x ≠ x

variable [IsTopologicalGroup G] [IsMulLeftInvariant μ] [BorelSpace G]

theorem normalised_at {a : V ≃ₗ[ℝ] V} (gen : generates P)
    (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (bad : ¬ ∃ d : V →ₗ[ℝ] V, ∀ y, P.p (B y) = P.p (B 1) + d (P.p y))
    (lim : limitAt D B x A) (gr : ∀ r : ℝ, 0 < r → ∀ u, A (D.δ r u) = D.δ r (A u))
    (lift : ∀ v, A (P.lift v) = P.lift (a v))
    (ess : essentialBlock P μ B a.toLinearMap) : Normalised P μ (normalise B x A) := by
  have eq : a.symm.toLinearMap.comp a.toLinearMap = LinearMap.id := by
    ext v
    exact a.symm_apply_apply v
  have rule := fun (y : G) (b : V →ₗ[ℝ] V) (h : blockAt P B y b) =>
    normalise_block (x := x) ((lim.symm hi).tangent.lip hi) gr lift h
  refine ⟨⟨_,normalise_lipschitz lim hf hi⟩,normalise_one,?_,?_,?_⟩
  · have h := rule x a.toLinearMap ⟨A.toMonoidHom,lim,gr,lift⟩
    rwa [eq,inv_mul_cancel] at h
  · rw [← eq]
    exact ess.transform x _ rule
  · by_contra! h
    exact bad ⟨_,normalise_affine (a := a.toLinearMap) gen lift h⟩

end QINilpotent.PaperII
