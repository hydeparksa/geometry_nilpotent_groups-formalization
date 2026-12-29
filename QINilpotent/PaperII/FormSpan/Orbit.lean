module

public import QINilpotent.PaperII.FormSpan.Minors

/-! Testing in a single orbit suffices modulo forms
annihilating it. A dense set of projections already gives all
the tests by finite dimensionality. -/
@[expose] public section
namespace QINilpotent.PaperII.FormSpan
open Module Filter Topology Set Metric NNReal Forms
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] {d : ℕ}
    {α β : Form V d} {W : Submodule ℝ (Form V d)}
variable {G : Subgroup (V ≃ₗ[ℝ] V)} {R S : Submodule ℝ V} {A : V →L[ℝ] V}
open MatrixGroup Adapted Variation Orbit

def Misses (G : Subgroup (V ≃ₗ[ℝ] V)) (R : Submodule ℝ V) (α : Form V d) : Prop :=
  ∀ A ∈ principal G, ∀ v : Fin d → V, (∀ i, v i ∈ push A R) → α v = 0

def Tests (G : Subgroup (V ≃ₗ[ℝ] V)) (R : Submodule ℝ V) (W : Submodule ℝ (Form V d)) : Prop :=
  ∀ A ∈ principal G, ∀ β : Form R d, β.compContinuousLinearMap (R.orthogonalProjectionOnto.comp A) ∈ W

theorem Tests.misses (h : Tests G R W) (p : PolarGroup G)
    (w : ∀ β ∈ W, pair V d α β = 0) : Misses G R α := by
  intro A a v m
  have t : α.compContinuousLinearMap (A.comp R.subtypeL) = 0 := by
    apply vanishes w
    rw [ContinuousLinearMap.adjoint_comp,Submodule.adjoint_subtypeL]
    exact h _ (adj_principal p a)
  have e (i) : ∃ x : R, A x.val = v i := by
    obtain ⟨x,n,y⟩ := m i
    exact ⟨⟨x,n⟩,y⟩
  choose x u using e
  have b : (A.comp R.subtypeL) ∘ x = v := funext u
  have z := DFunLike.congr_fun t x
  rwa [ContinuousAlternatingMap.compContinuousLinearMap_apply,b] at z

theorem Tests.complete (h : Tests G R W) (p : PolarGroup G)
    (m : ∀ α, Misses G R α → α ∈ W) : W = ⊤ :=
  span _ fun α t => m α (h.misses p t)

theorem dense_tests {S : Set (V →L[ℝ] V)} (a : principal G ⊆ closure S)
    (h : ∀ A ∈ S, ∀ β : Form R d, β.compContinuousLinearMap (R.orthogonalProjectionOnto.comp A) ∈ W) :
    Tests G R W := by
  intro A m β
  let L (X : V →L[ℝ] V) := β.compContinuousLinearMap (R.orthogonalProjectionOnto.comp X)
  have c : ContDiff ℝ ∞ L := by
    apply smooth_of_eval
    intro v
    exact β.toContinuousMultilinearMap.contDiff.comp
      (contDiff_pi.mpr fun i => R.orthogonalProjectionOnto.contDiff.comp
        (contDiff_id.clm_apply contDiff_const))
  exact closure_minimal (fun X x => h X x β)
    (W.isClosed_of_finiteDimensional.preimage c.continuous) (a m)

end QINilpotent.PaperII.FormSpan
