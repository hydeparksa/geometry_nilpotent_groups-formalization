module

public import QINilpotent.PaperII.Shared.QuotientMetric
public import QINilpotent.PaperII.Shared.LeafTensor
public import QINilpotent.PaperII.Shared.InvariantReduction

/-! Paper II §2, quotient step in red:minimal. The map on the leaf
descends to the normal quotient. We express affinity on the quotient
using its own horizontal projection, then pull the formula back. -/
@[expose] public section
namespace QINilpotent.PaperII
open MeasureTheory Measure NNReal

variable {G L V Z : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}
    [IsTopologicalGroup G] (E : Submodule ℝ V)

def Horizontal.quotientP (P : Horizontal e D V) (E : Submodule ℝ V) :
    G ⧸ P.I E → V ⧸ E :=
  Quotient.lift (fun x => E.mkQ (P.p x)) (by
    intro x y h
    have m := P.project_I E (QuotientGroup.leftRel_apply.mp h)
    rw [P.add,P.inv,neg_add_eq_sub] at m
    apply Eq.symm
    rw [← sub_eq_zero,← map_sub,← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact m)

variable [IsIsometricSMul G G]

def quotientAffine (P : Horizontal e D V) (E : Submodule ℝ V) : Prop :=
  letI : (P.I E).Normal := (Subgroup.normalClosure _).is_normal_topologicalClosure
  letI := quotientMetric (P.I E) (Subgroup.normalClosure _).isClosed_topologicalClosure
  ∀ (b : (G ⧸ P.I E) ≃ (G ⧸ P.I E)) (k j : ℝ≥0),
    LipschitzWith k b → LipschitzWith j b.symm →
      ∃ A : (V ⧸ E) →ₗ[ℝ] (V ⧸ E), ∀ x,
        P.quotientP E (b x) = P.quotientP E (b 1) + A (P.quotientP E x)

variable [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {μ : Measure G} [IsHaarMeasure μ] {B : G ≃ G} {K J : ℝ≥0}

theorem affine_modulo (T : Triangular e) (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (ha : ∀ᵐ x ∂μ, ∃ a : V →ₗ[ℝ] V, blockAt P B x a ∧ E.map a = E)
    (aff : quotientAffine P E) :
    ∃ A : (V ⧸ E) →ₗ[ℝ] (V ⧸ E), ∀ x, E.mkQ (P.p (B x)) =
      E.mkQ (P.p (B 1)) + A (E.mkQ (P.p x)) := by
  let _ : (P.I E).Normal := (Subgroup.normalClosure _).is_normal_topologicalClosure
  have cosets := (normal_closure T hf hi ha).2.1
  obtain ⟨f,i⟩ := cosets.bilip (Subgroup.normalClosure _).isClosed_topologicalClosure hf hi
  obtain ⟨A,hA⟩ := aff cosets.quotient K J f i
  exact ⟨A,fun x => hA x⟩

section Leaves
variable {F : Submodule ℝ V} {R : Triple V Z}
    {L' : Type*} [NormedAddCommGroup L'] [NormedSpace ℝ L']
    {e' : ExpChart (P.H F) L'} {D' : Dilations (P.H F)}

instance Horizontal.leaf_isometric (P : Horizontal e D V) (F : Submodule ℝ V) :
    IsIsometricSMul (P.H F) (P.H F) :=
  ⟨fun x => Isometry.of_dist_eq fun y z => dist_mul_left x.val y.val z.val⟩

instance Horizontal.leaf_locallyCompact (P : Horizontal e D V) (F : Submodule ℝ V) :
    LocallyCompactSpace (P.H F) :=
  (show IsClosed (P.H F : Set G) from
    (Subgroup.closure _).isClosed_topologicalClosure).locallyCompactSpace

/-- Almost-everywhere input on the leaf. The common kernel is intrinsic,
so preservation of this particular subspace is a consequence. -/
def leafBlocks (R : Triple V Z) (Q : Horizontal e' D' F) : Prop :=
  ∀ (f : P.H F ≃ P.H F) (k j : ℝ≥0), LipschitzWith k f → LipschitzWith j f.symm →
    ∀ᵐ x ∂(Measure.haar : Measure (P.H F)), ∃ a : F ≃ₗ[ℝ] F,
      blockAt Q f x a.toLinearMap ∧
        ∀ u v w : F, R.T (a u) (a v) (a w) = 0 ↔ R.T u v w = 0

theorem leaf_of_quotient (Q : Horizontal e' D' F) (T : Triangular e')
    (proj : ∀ x, Q.p x = leafProjection P F x)
    (blocks : leafBlocks R Q) (stable : F ≤ R.comparison (R.restricted F))
    (aff : quotientAffine Q (leafTensor R F).common) :
    affineLeaf P F (R.restricted F) := by
  let N := (leafTensor R F).common
  let U := R.restricted F
  have mem (x : F) : x ∈ N ↔ x.val ∈ U := by
    unfold N
    rw [stable_kernels R F stable,mem_leaf_first]
  intro f k j hf hi
  have ha : ∀ᵐ x ∂(Measure.haar : Measure (P.H F)),
      ∃ a, blockAt Q f x a ∧ N.map a = N := by
    apply (blocks f k j hf hi).mono
    rintro x ⟨a,hb,symm⟩
    refine ⟨_,hb,?_⟩
    ext z
    obtain ⟨w,rfl⟩ := a.surjective z
    rw [map_member]
    constructor
    · intro hw u v
      obtain ⟨b,rfl⟩ := a.surjective u
      obtain ⟨c,rfl⟩ := a.surjective v
      exact (symm b c w).mpr (hw b c)
    · exact fun hw b c => (symm b c w).mp (hw (a b) (a c))
  obtain ⟨A,hA⟩ := affine_modulo N T hf hi ha aff
  let i := N.mapQ U F.subtype (fun x hx => (mem x).mp hx)
  have read (x) : i (N.mkQ (Q.p x)) = U.mkQL (P.p x.val) := by
    rw [proj]
    rfl
  refine ⟨i.comp (A.comp N.mkQ),fun x => ?_⟩
  have eq := congrArg i (hA x)
  rw [map_add,read,read,proj] at eq
  exact eq

end Leaves

/-- Geometric input still required from the model of the leaf and the
minimality hypothesis. Only quotients of smaller horizontal rank with
a nonzero third layer and zero first kernel need be considered. -/
def lowerQuotients (P : Horizontal e D V) (R : Triple V Z) : Prop :=
  ∀ F : Submodule ℝ V, F ≠ ⊤ → F ≤ R.comparison (R.restricted F) →
    let N := (leafTensor R F).common
    Module.finrank ℝ (F ⧸ N) < Module.finrank ℝ V →
    (∃ q : Triple (F ⧸ N) Z, q.first = ⊥ ∧
      (∀ a b c : F, q.T (N.mkQ a) (N.mkQ b) (N.mkQ c) = R.T a b c) ∧
      ∃ x y z, q.T x y z ≠ 0) →
    ∃ (M : Submodule ℝ L) (e' : ExpChart (P.H F) M) (D' : Dilations (P.H F))
      (Q : Horizontal e' D' F), Nonempty (Triangular e') ∧
      (∀ x, Q.p x = leafProjection P F x) ∧ leafBlocks R Q ∧ quotientAffine Q N

theorem lowerQuotients.leaves {R : Triple V Z} (h : lowerQuotients P R) : smallerLeaves P R := by
  intro F hp hd stable
  obtain ⟨rank,tensor⟩ := stable_quotient R F hp hd stable
  obtain ⟨M,e',D',Q,⟨T⟩,proj,blocks,aff⟩ := h F hp stable rank tensor
  exact leaf_of_quotient Q T proj blocks stable aff

end QINilpotent.PaperII
