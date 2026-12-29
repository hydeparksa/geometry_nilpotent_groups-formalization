module

public import QINilpotent.PaperII.Homology.Naturality

/-! Exterior powers of the word space map onto chains. We shall
use this map before taking either of the two quotients. -/
@[expose] public section
namespace QINilpotent.PaperII.Homology
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Forms Cartan
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {q : W →ₗ[ℝ] L} {n : ℕ}

open exteriorPower

noncomputable def liftForm (q : W →ₗ[ℝ] L) (n : ℕ) :
    Form L n →ₗ[ℝ] Dual ℝ (⋀[ℝ]^n W) :=
  alternatingMapLinearEquiv.toLinearMap.comp (ContinuousAlternatingMap.toAlternatingMapLinear.comp
    (ContinuousAlternatingMap.compContinuousLinearMapCLM q.toContinuousLinearMap).toLinearMap)

omit [FiniteDimensional ℝ L] in
theorem lift_simple (α : Form L n) (v : Fin n → W) :
    liftForm q n α (ιMulti ℝ n v) = α (q ∘ v) :=
  alternatingMapLinearEquiv_apply_ιMulti
    (α.compContinuousLinearMap q.toContinuousLinearMap).toAlternatingMap v

omit [FiniteDimensional ℝ L] in
theorem lift_injective (hq : Function.Surjective q) (n : ℕ) :
    Function.Injective (liftForm q n) := by
  intro α β h
  apply ContinuousAlternatingMap.ext
  intro v
  obtain ⟨w,hw⟩ := Classical.axiomOfChoice (fun j => hq (v j))
  have p := LinearMap.congr_fun h (ιMulti ℝ n w)
  rwa [lift_simple,lift_simple,show q ∘ w = v from funext hw] at p

noncomputable def chain (q : W →ₗ[ℝ] L) (n : ℕ) :
    (⋀[ℝ]^n W) →ₗ[ℝ] Chain L n where
  toFun x := ((liftForm q n).flip x).toContinuousLinearMap
  map_add' x y := ContinuousLinearMap.ext fun α => map_add (liftForm q n α) x y
  map_smul' t x := ContinuousLinearMap.ext fun α => map_smul (liftForm q n α) t x

theorem chain_apply (q : W →ₗ[ℝ] L) (x : ⋀[ℝ]^n W) (α : Form L n) :
    chain q n x α = liftForm q n α x := rfl

theorem chain_simple (q : W →ₗ[ℝ] L) (v : Fin n → W) (α : Form L n) :
    chain q n (ιMulti ℝ n v) α = α (q ∘ v) := lift_simple α v

theorem chain_surjective (hq : Function.Surjective q) (n : ℕ) :
    Function.Surjective (chain q n) := by
  intro C
  obtain ⟨f,hf⟩ := LinearMap.dualMap_surjective_of_injective (lift_injective hq n) C.toLinearMap
  obtain ⟨x,rfl⟩ := (Module.evalEquiv ℝ (⋀[ℝ]^n W)).surjective f
  exact ⟨x,ContinuousLinearMap.ext fun α => LinearMap.congr_fun hf α⟩

theorem chain_natural {B : W →L[ℝ] W} {A : L →L[ℝ] L}
    (b : ∀ w, A (q w) = q (B w)) (x : ⋀[ℝ]^n W) (α : Form L n) :
    chain q n (wedgeMap n B x) α = chain q n x (α.compContinuousLinearMap A) := by
  rw [chain_apply,chain_apply]
  induction x using wedge_induction with
  | simple v =>
    simp only [Adapted.wedge_apply,lift_simple,ContinuousAlternatingMap.compContinuousLinearMap_apply,
      Function.comp_def,b]
  | zero => simp
  | add x y h k => rw [map_add,map_add,map_add,h,k]
  | smul t x h => rw [map_smul,map_smul,map_smul,h]

end QINilpotent.PaperII.Homology
