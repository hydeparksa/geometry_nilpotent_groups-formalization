module

public import QINilpotent.PaperI.ExteriorChain.Weights

/-! The exterior relation at height one before changing lists. The coefficients
are independent of the scale. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Scaling Areas
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace L] [BorelSpace L] {ν : Measure L} [IsAddHaarMeasure ν]
    (H : Stratified e δ i c)
    {X Y : L} {u : Family e μ}
    {k N : ℕ} {a b d : ℝ} {Y' : ℕ → L} {z : ℕ → ℕ → Family e μ}

noncomputable def correction (X : L) (Y' : ℕ → L) (N t : ℕ) (f : ℕ → ℝ)
    (u : Family e μ) : Family e μ :=
   ∑ j ∈ Finset.range N, f j • ((D (stratifiedLaw H) X) ^ (t+(N-j))) (D (stratifiedLaw H) (Y' j) u)

def Relation (ν : Measure L) (X : L) (Y' : ℕ → L) (b : ℝ) (k N t : ℕ) (f : ℕ → ℝ)
    (u : Family e μ) : Prop :=
  High (Square μ) ν (((D (stratifiedLaw H) X) ^ (t+(k+1+N))) u -
    atHeight (3-b) (correction H X Y' N t f u))

theorem relation
    (start : High (Square μ) ν (atHeight 1 (z 0 0 - u)))
    (step : ∀ h < k+1, ∀ j < N, High (Square μ) ν
      (D (stratifiedLaw H) X (level b z h j) - level b z h (j+1) + level b z (h+1) j))
    (stop : ∀ h, z h N = 0)
    (term : ∀ j, z (k+1) j = atHeight (a+b*j) (D (stratifiedLaw H) (Y' j) (d • u)))
    (degree : d ≠ 0 → a = b*k+3) :
    ∃ f : ℕ → ℝ, (d = 0 → f = 0) ∧ Relation H ν X Y' b k N 0 f (atHeight 1 u) := by
  have stop' (h : ℕ) : level b z h N = 0 := by
    rw [level,stop]; exact map_zero (heightMap _ _ _)
  obtain ⟨f,hf⟩ := descend H (level b z) step stop' 0 (Nat.zero_le _) 0 (Nat.zero_le _)
  refine ⟨fun j => f j * d,fun hd => funext fun j => by rw [hd,mul_zero]; rfl,?_⟩
  have h0 : level b z 0 0 = atHeight 1 (z 0 0) := by simp [level]
  rw [h0,Nat.sub_zero,Nat.sub_zero] at hf
  have he := hf.sub (squareCosts μ) (start.power_D (squareCosts μ) H X (k+1+N))
  rw [atHeight_sub,map_sub] at he
  unfold Relation correction
  rw [atHeight_sum]
  simp only [Nat.zero_add]
  have pre (j : ℕ) :
      f j • (D (stratifiedLaw H) X ^ (N-j)) (level b z (k+1) j) =
      atHeight (3-b) ((f j*d) • (D (stratifiedLaw H) X ^ (N-j))
        (D (stratifiedLaw H) (Y' j) (atHeight 1 u))) := by
    rw [weighted_last H j (term j) degree,map_smul,smul_smul,atHeight_smul,atHeight_pow]
  simp_rw [pre] at he
  convert he using 1
  abel

end Exterior

end QINilpotent.PaperI
