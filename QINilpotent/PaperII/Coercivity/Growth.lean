module

public import QINilpotent.PaperII.Coercivity.Moved

/-! The second criterion, expressed directly on the graded
automorphisms. A positive highest-ray coefficient with a positive
weight in a derived direction suffices. -/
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

def positiveTest (H : Stratified e D i c) (M : Subgroup (V ≃ₗ[ℝ] V)) :=
  ∃ P, HomologyTest e D P ∧ (∀ a ∈ M, ∀ A, Realises H a A → 0 ≤ P A) ∧
    ∃ X ∈ derived (alg (fullGroup H.horizontal)), ∀ b : ℝ,
      ∃ t : ℝ, 0 ≤ t ∧ ∃ a A, operator a = flow X t ∧ Realises H a A ∧ b < P A

theorem positive_of_growth (t : Tested H ρ) (r : PositiveGrowth ρ M v ℓ) :
    positiveTest H M := by
  obtain ⟨P,k,q⟩ := t v ℓ
  obtain ⟨n,X,x,h⟩ := r
  refine ⟨P,k,fun a ma A m => ?_,X,x,fun b => ?_⟩
  · rw [q m]; exact n _ (mem_operators.mpr ma)
  obtain ⟨s,u,d⟩ := h b
  obtain ⟨a,ma,m⟩ := (closed_full H).line ((closed_alg (closed_full H)).ideal.le x) s
  obtain ⟨A,z⟩ := realisation (H := H) ma
  exact ⟨s,u,a,A,m,z,by rwa [q z,m]⟩

theorem ray_test {D₀ : T} {ν : T →ₗ[ℝ] ℝ} (p : PolarGroup (fullGroup H.horizontal))
    (s : NormalBetween (fullGroup H.horizontal) M) (t : Tested H ρ)
    (u : Torus (fullGroup H.horizontal) T) (r : Regular (fullGroup H.horizontal) D₀)
    (h : Ray ρ D₀ ν v) (q : NonnegativeOn ρ v D₀ M)
    (g : ∃ Z : T, Z.val ∈ derived (alg (fullGroup H.horizontal)) ∧ 0 < ν Z) :
    positiveTest H M := by
  obtain ⟨Z,x,b⟩ := g
  have a : 0 < ⟪v,v⟫ := by rw [real_inner_self_eq_norm_sq,h.unit,one_pow]; exact one_pos
  exact positive_of_growth t (growth_of_eigen (ℓ := (innerSL ℝ v).toLinearMap)
    (closed_full H) x b (mem_weight_rep.mp h.eigen Z) a
    (fun _ m => red_ray (closed_full H) p u r s.toIntermediate h q m))

open MeasureTheory Measure Energy

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
include μ

theorem rigid_of_tests (p : PolarGroup (fullGroup H.horizontal))
    (hi : Adapted.Irreducible (fullGroup H.horizontal))
    (nz : ∃ x y z, H.tensor.T x y z ≠ 0) (s : NormalBetween (fullGroup H.horizontal) M)
    (test : fixedTest H M ∨ positiveTest H M) : constrainedRigidity μ H.horizontal M := by
  rcases test with f | ⟨P,k,d,X,x,m⟩
  · obtain ⟨W,ng,ip,fd,σ,q,h⟩ := words_exist e i c
    obtain ⟨n,j,r⟩ := (detects_iff p h s).mp f
    exact detected μ p hi nz s (tested p h n j) r
  · obtain ⟨W,ng,ip,fd,ρ,v,ℓ,t,a⟩ := realise_test p k
    apply detected μ p hi nz s t
    apply PositiveGrowth.detects (w := v) (ℓ := ℓ) _ (closed_full H) s.toIntermediate
    refine ⟨?_,X,x,fun b => ?_⟩
    · rintro _ ⟨b,mb,rfl⟩
      obtain ⟨A,w⟩ := realisation (H := H) (s.upper mb)
      rw [← a w]
      exact d b mb A w
    obtain ⟨r,rn,y,A,l,h,z⟩ := m b
    exact ⟨r,rn,by rwa [a h,l] at z⟩

open NNReal

/-- Paper II, Proposition red:test. Either a compact fixed class moved by
the derived algebra or a non-negative test with unbounded growth suffices.
The growing direction need not be symmetric. -/
theorem red_test (p : PolarGroup (fullGroup H.horizontal))
    (hi : Adapted.Irreducible (fullGroup H.horizontal))
    (nz : ∃ x y z, H.tensor.T x y z ≠ 0) (s : NormalBetween (fullGroup H.horizontal) M)
    (test : fixedTest H M ∨ positiveTest H M) {B : G ≃ G} {r l : ℝ≥0}
    (hf : LipschitzWith r B) (hb : LipschitzWith l B.symm) (hc : cosetBlocks μ H.horizontal M B) :
    gradedAffine D B :=
  affine_on_coset H μ (rigid_of_tests μ p hi nz s test) hf hb hc

theorem global_of_tests (p : PolarGroup (fullGroup H.horizontal))
    (hi : Adapted.Irreducible (fullGroup H.horizontal))
    (nz : ∃ x y z, H.tensor.T x y z ≠ 0)
    (test : fixedTest H (fullGroup H.horizontal) ∨ positiveTest H (fullGroup H.horizontal)) :
    globalAffinity D :=
  global_on_full H μ (rigid_of_tests μ p hi nz (.self _) test)

end QINilpotent.PaperII.Coercivity
