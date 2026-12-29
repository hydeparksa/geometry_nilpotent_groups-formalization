module

public import QINilpotent.PaperII.Euler.Trace

/-! Identify the dual of the space of invariant forms with the
usual exterior power. The equivalence is natural for all endomorphisms. -/
@[expose] public section
namespace QINilpotent.PaperII.Euler
open Module Filter Topology Set Metric Forms Homology
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {n : ℕ}

open exteriorPower

noncomputable def algebraic (L : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] (n : ℕ) :
    Form L n ≃ₗ[ℝ] (L [⋀^Fin n]→ₗ[ℝ] ℝ) :=
  LinearEquiv.ofBijective ContinuousAlternatingMap.toAlternatingMapLinear
    ⟨ContinuousAlternatingMap.toAlternatingMap_injective,fun f =>
      ⟨{ f with cont := Adapted.multi_cont f.toMultilinearMap },rfl⟩⟩

noncomputable def exteriorEquiv (L : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] (n : ℕ) :
    (⋀[ℝ]^n L) ≃ₗ[ℝ] Chain L n :=
  (Module.evalEquiv ℝ _).trans
    (((algebraic L n).trans alternatingMapLinearEquiv).dualMap.trans
      LinearMap.toContinuousLinearMap)

theorem exterior_simple (v : Fin n → L) :
    exteriorEquiv L n (ιMulti ℝ n v) = simple v :=
  ContinuousLinearMap.ext fun α => alternatingMapLinearEquiv_apply_ιMulti α.toAlternatingMap v

theorem chain_finrank (L : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] (n : ℕ) :
    finrank ℝ (Chain L n) = (finrank ℝ L).choose n :=
  (exteriorEquiv L n).finrank_eq.symm.trans (exteriorPower.finrank_eq _ _ _)

omit [FiniteDimensional ℝ L] in
theorem push_simple (A : L →L[ℝ] L) (v : Fin n → L) :
    pushChain A n (simple v) = simple (A ∘ v) := rfl

theorem push_exterior (A : L →L[ℝ] L) (n : ℕ) :
    pushChain A n = (exteriorEquiv L n).conj (exteriorPower.map n A.toLinearMap) := by
  have e : (pushChain A n).comp (exteriorEquiv L n).toLinearMap =
      (exteriorEquiv L n).toLinearMap.comp (exteriorPower.map n A.toLinearMap) := by
    apply LinearMap.ext_on (ιMulti_span ℝ n L)
    rintro _ ⟨v,rfl⟩
    simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,exterior_simple,map_apply_ιMulti,push_simple]
    rfl
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (exteriorEquiv L n).surjective x
  rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
  exact LinearMap.congr_fun e y

theorem trace_transport {E F : Type*} [AddCommMonoid E] [AddCommMonoid F]
    [Module ℝ E] [Module ℝ F] (e : E ≃ₗ[ℝ] F) (A : E →ₗ[ℝ] E) :
    LinearMap.trace ℝ _ (e.conj A) = LinearMap.trace ℝ _ A := by
  let _ : AddCommGroup E := Module.addCommMonoidToAddCommGroup ℝ
  let _ : AddCommGroup F := Module.addCommMonoidToAddCommGroup ℝ
  exact LinearMap.trace_conj' A e

theorem det_chain (A : L →L[ℝ] L) :
    (1-A).det = ∑ n ∈ Finset.range (finrank ℝ L+1), (-1)^n *
      LinearMap.trace ℝ _ (pushChain A n) := by
  change LinearMap.det (1 - A.toLinearMap) = _
  rw [det_alternating]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [push_exterior]
  rw [trace_transport]

end QINilpotent.PaperII.Euler
