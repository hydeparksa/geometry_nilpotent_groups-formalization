module

public import QINilpotent.PaperII.Shared.ShiftGroup
public import QINilpotent.PaperII.Shared.ContactProof

/-! Paper II §2, red:shifts. Apply the layer induction to the closed
subgroup on which the left and right translations agree with a single
chosen differential. -/
@[expose] public section
namespace QINilpotent.PaperII
open Filter Topology NNReal

variable {G L V Z Q H : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}
    [Group Q] [Group H] [TopologicalSpace H]
    {S : SecondLayer P Q Z} {C : ThirdLayer S H}
    {A : G →* G} {B : G ≃ G} {u : G} {b : ℝ → G} {j : ℕ} {K J : ℝ≥0}

open MeasureTheory Measure

variable [IsIsometricSMul G G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] {μ : Measure G}
    [IsHaarMeasure μ] [IsTopologicalGroup H] [T2Space H]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z]
    {T : Triangular e} {M : Grading T D} {E : Submodule ℝ V} {R : Triple V Z}
    {o : G}

/-- Geometric inputs of the translation comparison. The product law
through degree three gives the contact equations for the conjugated translations. -/
structure ComparisonData (C : ThirdLayer S H) (μ : Measure G) (R : Triple V Z)
    (E : Submodule ℝ V) (B : G ≃ G) : Prop where
  one : B 1 = 1
  blocks : ∀ᵐ x ∂μ, ∃ a : V →ₗ[ℝ] V, blockAt P B x a ∧ E.map a = E
  common : R.common = ⊥
  gen : generates P
  product : productLaw C R
  branch : (∀ a ∈ E, ∀ v ∈ E, ∀ y ∈ E, R.T a v y = 0) ∨
    ((∀ a ∈ E, ∀ v, ∀ y ∈ R.restricted E, R.T a v y = 0) ∧ affineLeaf P E (R.restricted E))

namespace ComparisonData

variable (data : ComparisonData C μ R E B) (hf : LipschitzWith K B)
    (hi : LipschitzWith J B.symm) (hl : limitAt D B o A)
    (graded : ∀ r : ℝ, 0 < r → ∀ u, A (D.δ r u) = D.δ r (A u))

include data hf hi hl graded

omit [IsTopologicalGroup H] [T2Space H] in
theorem motion (T : Triangular e) (hb : Homogeneous D j b) (hj : 2 ≤ j)
    (mem : ∀ t, b t ∈ P.I E) (prior : ∀ t, transferred C B A (b t)) :
    MotionLine C B A j b := by
  have zero := hb.vertical (P := P) hj (hl.lip hf).continuous graded
  refine ⟨data.one,hb,zero,prior,fun t => ?_⟩
  obtain ⟨p,w,z⟩ := translation_coordinates T S hf hi data.blocks (mem t) hj (hb.power t)
    data.common data.gen (C.higher (zero t) (prior t)) (data.product.contact μ hf hi (b t)) data.branch
  exact ⟨p,w,z⟩

omit [IsTopologicalGroup H] [T2Space H] in
theorem step (M : Grading T D) (p : ℕ) (hp : 1 ≤ p) (v : L) (_ : v ∈ T.stage p)
    (hv : M.pure p v) (iv : inLie e (P.I E) v)
    (past : ∀ t : ℝ, ∀ x : G, swapFactor x (e.exp (t • v)) ∈ identified C B A) :
    inLie e (identified C B A) v := by
  intro t
  have hv' : M.pure p (t • v) := by
    intro r hr
    rw [map_smul,hv r hr,smul_comm]
  have prior : ∀ s : ℝ, transferred C B A (e.exp (s • t • v)) := by
    intro s x y
    rw [smul_smul]
    exact (past (s*t) x y).1
  have h := data.motion hf hi hl graded T (M.line hv') (Nat.succ_le_succ hp) (iv.smul t) prior
  intro x
  simpa only [one_smul] using! h.shifts hf hl graded x

theorem directions (M : Grading T D) (p : ℕ) (hp : 1 ≤ p) (v : L) (hv : v ∈ T.stage p)
    (iv : inLie e (P.I E) v) : inLie e (identified C B A) v := by
  have : (P.I E).Normal := (Subgroup.normalClosure _).is_normal_topologicalClosure
  have cl : IsClosed (P.I E : Set G) := (Subgroup.normalClosure _).isClosed_topologicalClosure
  have cg : IsClosed (identified C B A : Set G) :=
    shiftGroup_closed (C.cq.comp hf.continuous)
      (show Continuous (C.q.comp A) from C.cq.comp (hl.lip hf).continuous)
  exact M.induction cl cg (P.scale_I E) (data.step hf hi hl graded M) hp hv iv

theorem shifts (M : Grading T D) {v : L} (hv : v ∈ T.stage 1) (iv : inLie e (P.I E) v)
    (t : ℝ) (x : G) :
    C.q (B (x * e.exp (t • v))) = C.q (B x) * C.q (A (e.exp (t • v))) ∧
    C.q (B (e.exp (t • v) * x)) = C.q (A (e.exp (t • v))) * C.q (B x) :=
  data.directions hf hi hl graded M 1 le_rfl v hv iv t x

theorem horizontal_commutator (M : Grading T D) (v : V) (hv : v ∈ E) (x : G) :
    swapFactor x (P.lift v) ∈ (identified C B A).normalCore := by
  have : (P.I E).Normal := (Subgroup.normalClosure _).is_normal_topologicalClosure
  have cl : IsClosed (P.I E : Set G) := (Subgroup.normalClosure _).isClosed_topologicalClosure
  have cg : IsClosed (identified C B A : Set G) :=
    shiftGroup_closed (C.cq.comp hf.continuous)
      (show Continuous (C.q.comp A) from C.cq.comp (hl.lip hf).continuous)
  have iv : inLie e (P.I E) (P.incl v) := by
    intro t
    rw [← map_smul]
    exact P.mem_I E (E.smul_mem t hv)
  exact M.swap_core cl cg (data.directions hf hi hl graded M 1 le_rfl)
    (by rw [T.start]; exact Submodule.mem_top) iv x

end ComparisonData
end QINilpotent.PaperII
