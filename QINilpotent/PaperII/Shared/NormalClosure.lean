module

public import QINilpotent.PaperII.Shared.Horizontal

/-! Paper II §2, red:normal and the opening of red:shift. We state the
pointwise differentiation hypothesis using the first block a of a graded
homomorphism A. Invertibility of A and preservation by the inverse are
consequences. -/
@[expose] public section
namespace QINilpotent.PaperII
open MeasureTheory Measure Filter Topology NNReal

variable {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}
    {E : Submodule ℝ V} {K J : ℝ≥0} {B : G ≃ G} {x : G}
    {a : V →ₗ[ℝ] V}

def blockAt (P : Horizontal e D V) (F : G → G) (x : G) (a : V →ₗ[ℝ] V) : Prop :=
  ∃ A : G →* G, limitAt D F x A ∧ (∀ r : ℝ, 0 < r → ∀ u, A (D.δ r u) = D.δ r (A u)) ∧
    ∀ v, A (P.lift v) = P.lift (a v)

variable [IsIsometricSMul G G] [LocallyCompactSpace G]

theorem blockAt.firstOrder (hb : blockAt P B x a) (hf : LipschitzWith K B)
    (hi : LipschitzWith J B.symm) (ha : E.map a = E) : firstOrder (P.lines E) B x := by
  obtain ⟨A,h,hd,hl⟩ := hb
  have bij := h.bijective hf hi
  refine firstOrder.of_limit (MulEquiv.ofBijective A bij) ?_ hd h
  change Set.BijOn A _ _
  refine ⟨?_,bij.1.injOn,?_⟩
  · intro y hy
    obtain ⟨v,hv,rfl⟩ := (P.mem_generators E).mp hy
    exact (P.mem_generators E).mpr ⟨a v,ha ▸ (show a v ∈ E.map a from ⟨v,hv,rfl⟩),(hl v).symm⟩
  · intro y hy
    obtain ⟨v,hv,rfl⟩ := (P.mem_generators E).mp hy
    rw [← ha] at hv
    obtain ⟨u,hu,rfl⟩ := hv
    exact ⟨_,(P.mem_generators E).mpr ⟨u,hu,rfl⟩,hl u⟩

variable [IsTopologicalGroup G] (T : Triangular e)

omit [LocallyCompactSpace G] in
include T in
theorem scalar_normal {X : Type*} [MetricSpace X] {f : G → X} (hf : LipschitzWith K f)
    (h : ∀ v ∈ E, ∀ t : ℝ, ∀ g, f (g * P.lift (t • v)) = f g) :
    P.I E ≤ periods f := by
  have := periods_normal T hf
  have gen : (P.lines E).generators ⊆ (periods f : Set G) := by
    rintro _ ⟨v,t,rfl⟩
    exact h v.val v.property t
  exact (Subgroup.normalClosure _).topologicalClosure_minimal
    (Subgroup.normalClosure_le_normal gen) (periods_closed hf.continuous)

variable [FiniteDimensional ℝ V]
omit [LocallyCompactSpace G] in

/-- At every differentiation point the block preserves E, once the map
respects the cosets of I_E. Only the inverse Lipschitz bound is needed. -/
theorem blockAt.invariant (hb : blockAt P B x a) (hi : LipschitzWith J B.symm)
    (hr : respects B (P.I E)) : E.map a = E := by
  obtain ⟨A,h,_,hl⟩ := hb
  have inj : Function.Injective a := by
    intro v w eq
    have d := h.lower hi (P.lift v) (P.lift w)
    rw [hl, hl, eq, dist_self, mul_zero] at d
    have same := dist_eq_zero.mp (le_antisymm d dist_nonneg)
    simpa [Horizontal.lift,P.proj] using congrArg P.p same
  apply Submodule.eq_of_le_of_finrank_le _ (E.equivMapOfInjective a inj).finrank_eq.le
  rintro _ ⟨v,hv,rfl⟩
  have lim := (P.cont.tendsto _).comp (h (P.lift v))
  rw [hl, show P.p (P.lift (a v)) = a v from P.proj _] at lim
  apply E.isClosed_of_finiteDimensional.mem_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with r hr'
  have pos : 0 < r := hr'
  have inI : D.δ r (P.lift v) ∈ P.I E := by
    rw [Horizontal.lift, P.dilate pos]
    exact P.mem_I E (E.smul_mem r hv)
  have he := P.project_I E (hr x (x * D.δ r (P.lift v)) (by simpa using inI))
  let y := (B x)⁻¹ * B (x * D.δ r (P.lift v))
  have eq := P.scale pos ((D.δ r).symm y)
  rw [MulEquiv.apply_symm_apply] at eq
  change P.p ((D.δ r).symm y) ∈ E
  have aux : P.p y ∈ E := he
  rw [eq] at aux
  simpa [smul_smul, pos.ne'] using E.smul_mem r⁻¹ aux

variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {μ : Measure G} [IsHaarMeasure μ]

include T in
theorem normal_closure (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (ha : ∀ᵐ x ∂μ, ∃ a : V →ₗ[ℝ] V, blockAt P B x a ∧ E.map a = E) :
    carriesCosets B (P.H E) ∧ carriesCosets B (P.I E) ∧
    (∀ x y, let N : Set G := P.I E
            Metric.infDist ((B x)⁻¹ * B y) N ≤ (K : ℝ) * Metric.infDist (x⁻¹ * y) N ∧
            Metric.infDist (x⁻¹ * y) N ≤ (J : ℝ) * Metric.infDist ((B x)⁻¹ * B y) N) ∧
    ∀ x a, blockAt P B x a → E.map a = E := by
  have hb : ∀ᵐ x ∂μ, firstOrder (P.lines E) B x := ha.mono fun x hx => by
    obtain ⟨a,h,he⟩ := hx
    exact h.firstOrder hf hi he
  obtain ⟨leafImage,normalImage,bounds⟩ := cosets_of_ae T hf hi (inverse_quasi D μ hf hi) hb
  refine ⟨leafImage,normalImage,bounds,fun x a ha => ha.invariant hi ?_⟩
  intro u v huv
  have mem : B v ∈ B '' {w | u⁻¹ * w ∈ normalLeaf (P.lines E).generators} :=
    ⟨v,huv,rfl⟩
  rw [normalImage u] at mem
  exact mem

end QINilpotent.PaperII
