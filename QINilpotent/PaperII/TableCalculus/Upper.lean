module

public import QINilpotent.PaperII.TableCalculus.HalfSums

/-! Every non-zero internal weight is on the stated list and has a real multidegree. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Set LieAlgebra
open Serre

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {A : Datum (Option ι)}
    {δ a b : Option ι → ℤ} {u v w : ι → ℤ} {o l : ι} {j k : ℤ}
    {σ : (Option ι → ℤ) → Prop}

namespace Table

theorem lengthA (j : ℤ) (v : Fin 2 → ℤ) :
    aTwoScale.norm (offset (midA j) v) = qa (v 0) (v 1) := by
  rw [aTwoScale.translate (zeroA j),aTwoScale.null (nullA j),zero_add,formA]

theorem allowedA {σ : (Option (Fin 2) → ℤ) → Prop} (s : Support aTwo σ)
    {v : Fin 2 → ℤ} (h : σ (offset (midA j) v)) : v = 0 ∨ v ∈ rootsA := by
  have t := aTwoScale.bound (s.occurs h) aTwoBound (by decide)
  rw [lengthA] at t
  exact classifyA v t

theorem realA {σ : (Option (Fin 2) → ℤ) → Prop} (s : Support aTwo σ)
    {v : Fin 2 → ℤ} (h : σ (offset (midA j) v)) (n : v ≠ 0) :
    RealDegree aTwo (offset (midA j) v) := by
  apply aTwoScale.positive_real (s.occurs h)
  rw [lengthA]
  exact (show ∀ u ∈ rootsA, 0 < qa (u 0) (u 1) from by decide) v
    ((allowedA s h).resolve_left n)

theorem lengthS (j : ℤ) (v : Fin 2 → ℤ) :
    gShortScale.norm (offset (midS j) v) = qg (v 0) (v 1) := by
  rw [gShortScale.translate (zeroS j),gShortScale.null (nullS j),zero_add,formS]

theorem allowedS {σ : (Option (Fin 2) → ℤ) → Prop} (s : Support gShort σ)
    {v : Fin 2 → ℤ} (h : σ (offset (midS j) v)) : v = 0 ∨ v ∈ rootsG := by
  have t := gShortScale.bound (s.occurs h) gShortBound (by decide)
  rw [lengthS] at t
  exact classifyG v t

theorem realS {σ : (Option (Fin 2) → ℤ) → Prop} (s : Support gShort σ)
    {v : Fin 2 → ℤ} (h : σ (offset (midS j) v)) (n : v ≠ 0) :
    RealDegree gShort (offset (midS j) v) := by
  apply gShortScale.positive_real (s.occurs h)
  rw [lengthS]
  exact (show ∀ u ∈ rootsG, 0 < qg (u 0) (u 1) from by decide) v
    ((allowedS s h).resolve_left n)

theorem lengthL (j : ℤ) (v : Fin 2 → ℤ) :
    gLongScale.norm (offset (midL j) v) = qg (v 0) (v 1) := by
  rw [gLongScale.translate (zeroL j),gLongScale.null (nullL j),zero_add,formL]

theorem allowedL {σ : (Option (Fin 2) → ℤ) → Prop} (s : Support gLong σ)
    {v : Fin 2 → ℤ} (h : σ (offset (midL j) v)) : v = 0 ∨ v ∈ rootsG := by
  have t := gLongScale.bound (s.occurs h) gLongBound (by decide)
  rw [lengthL] at t
  exact classifyG v t

theorem realL {σ : (Option (Fin 2) → ℤ) → Prop} (s : Support gLong σ)
    {v : Fin 2 → ℤ} (h : σ (offset (midL j) v)) (n : v ≠ 0) :
    RealDegree gLong (offset (midL j) v) := by
  apply gLongScale.positive_real (s.occurs h)
  rw [lengthL]
  exact (show ∀ u ∈ rootsG, 0 < qg (u 0) (u 1) from by decide) v
    ((allowedL s h).resolve_left n)

theorem lengthB (v : Fin 3 → ℤ) :
    bThreeScale.norm (offset midB v) = 2 + qb (v 0) (v 1) (v 2) := by
  rw [bThreeScale.translate zeroB,normB,formB]

theorem allowedB {σ : (Option (Fin 3) → ℤ) → Prop} (s : Support bThree σ)
    {v : Fin 3 → ℤ} (h : σ (offset midB v)) : v = 0 ∨ v ∈ vecB := by
  have t := bThreeScale.bound (s.occurs h) bThreeBound (by decide)
  rw [lengthB] at t
  exact classifyB v (by omega)

theorem realB {σ : (Option (Fin 3) → ℤ) → Prop} (s : Support bThree σ)
    {v : Fin 3 → ℤ} (h : σ (offset midB v)) :
    RealDegree bThree (offset midB v) := by
  apply bThreeScale.positive_real (s.occurs h)
  rw [lengthB]
  unfold qb
  nlinarith [sq_nonneg (v 1-v 0),sq_nonneg (v 2-v 1)]

theorem lengthC (j : ℤ) (v : Fin 3 → ℤ) :
    cThreeScale.norm (offset (midC j) v) = qc (v 0) (v 1) (v 2) := by
  rw [cThreeScale.translate (zeroC j),cThreeScale.null (nullC j),zero_add,formC]

theorem allowedC {σ : (Option (Fin 3) → ℤ) → Prop} (s : Support cThree σ)
    {v : Fin 3 → ℤ} (h : σ (offset (midC j) v)) : v = 0 ∨ v ∈ rootsC := by
  have t := cThreeScale.bound (s.occurs h) cThreeBound (by decide)
  rw [lengthC] at t
  exact classifyC v t

theorem realC {σ : (Option (Fin 3) → ℤ) → Prop} (s : Support cThree σ)
    {v : Fin 3 → ℤ} (h : σ (offset (midC j) v)) (n : v ≠ 0) :
    RealDegree cThree (offset (midC j) v) := by
  apply cThreeScale.positive_real (s.occurs h)
  rw [lengthC]
  exact (show ∀ u ∈ rootsC, 0 < qc (u 0) (u 1) (u 2) from by decide) v
    ((allowedC s h).resolve_left n)

theorem allowedSpin {σ : (Option (Fin 3) → ℤ) → Prop} (s : Support bThree σ)
    {a : Option (Fin 3) → ℤ} (h : σ a) : a ∈ spin ∨ a none = 2 := by
  have t := bThreeScale.bound (s.occurs h) bThreeBound (by decide)
  have := heightSpin a t
  have := s.positive h
  exact or_iff_not_imp_right.mpr fun n => classifySpin a (by omega) t

theorem realSpin {σ : (Option (Fin 3) → ℤ) → Prop} (s : Support bThree σ)
    {a : Option (Fin 3) → ℤ} (h : σ a) : RealDegree bThree a := by
  apply bThreeScale.positive_real (s.occurs h)
  have k := s.positive h
  nlinarith [spin_form a,sq_nonneg (a none - 2 * a (some 0)),
    sq_nonneg (a none + 2 * a (some 0) - 2 * a (some 1)),
    sq_nonneg (a none + 2 * a (some 1) - 2 * a (some 2))]

end Table

end QINilpotent.PaperII.Higher
