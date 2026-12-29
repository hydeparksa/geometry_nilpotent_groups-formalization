module

public import QINilpotent.PaperII.Polynomial.Primitive

/-! Interchange of two test functions cancels the convolution in the
divergence formula. On a small ball a functional killed by all ordinary
derivatives is therefore determined by its value on one bump. -/
@[expose] public section
namespace QINilpotent.PaperII.Weak
open Module MeasureTheory Measure Filter Topology Set Metric
open scoped ContDiff

variable {G L : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {Ω : Set G}

theorem value_sum {ι : Type*} (s : Finset ι) (f : ι → Test e Ω) (x : L) :
    value (∑ i ∈ s, f i) x = ∑ i ∈ s, value (f i) x :=
  _root_.map_sum (LinearMap.proj (e.exp x) ∘ₗ (tests e Ω).subtype) f s

variable [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    (ν : Measure L) [IsAddHaarMeasure ν]
    {a : L} {r : ℝ} {F : Functional e Ω}

noncomputable def mass (ν : Measure L) [IsAddHaarMeasure ν] (φ : Test e Ω) :=
  ∫ x, value φ x ∂ν

theorem divergence (room : closedBall a (2*r) ⊆ e.exp ⁻¹' Ω)
    {φ ψ : Test e Ω} (hs : tsupport (value φ) ⊆ ball a r)
    (ht : tsupport (value ψ) ⊆ ball a r) :
    ∃ f : Fin (finrank ℝ L) → Test e Ω, ∀ x,
      value (∑ j, ordinary (finBasis ℝ L j) (f j)) x =
        (∫ y, value ψ y * value φ (x+a-y) ∂ν) - mass ν ψ * value φ x := by
  let b := finBasis ℝ L
  let m := flux ν a (value φ) (value ψ)
  have sm (i) := flux_smooth ν (value_smooth φ) (value_smooth ψ) (value_compact ψ) a (b.coord i)
  have sub (i) := flux_support ν hs ht (b.coord i)
  have ck (i) : HasCompactSupport (m (b.coord i)) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (sub i)
  let f (i) := ofChart _ (sm i) (ck i) ((sub i).trans room)
  refine ⟨f,fun x => ?_⟩
  have eq (i) : value (f i) = m (b.coord i) := funext (value_ofChart _ _ _)
  rw [value_sum]
  simp_rw [ordinary_value,eq]
  exact flux_divergence ν (value_smooth φ) (value_smooth ψ) (value_compact ψ) a x

theorem local_swap (room : closedBall a (2*r) ⊆ e.exp ⁻¹' Ω)
    (h : ∀ v, weakOrd e Ω v F = 0)
    {φ ψ : Test e Ω} (hs : tsupport (value φ) ⊆ ball a r)
    (ht : tsupport (value ψ) ⊆ ball a r) :
    mass ν φ • F ψ = mass ν ψ • F φ := by
  obtain ⟨p,hp⟩ := divergence ν room hs ht
  obtain ⟨q,hq⟩ := divergence ν room ht hs
  let d (f : Fin (finrank ℝ L) → Test e Ω) := ∑ j, ordinary (finBasis ℝ L j) (f j)
  have eq : d p - d q = mass ν φ • ψ - mass ν ψ • φ := by
    apply value_ext
    intro x
    have swap := integral_sub_left_eq_self (fun y => value ψ y * value φ (x+a-y)) ν (x+a)
    simp only [sub_sub_cancel,mul_comm (value ψ _)] at swap
    change value (d p) x - value (d q) x = mass ν φ * value ψ x - mass ν ψ * value φ x
    rw [show value (d p) x = _ from hp x,show value (d q) x = _ from hq x]
    have same : (∫ y, value ψ y * value φ (x+a-y) ∂ν) =
        ∫ y, value φ y * value ψ (x+a-y) ∂ν := by
      simpa only [mul_comm (value ψ _)] using swap.symm
    rw [same]
    abel
  have kill (f : Fin (finrank ℝ L) → Test e Ω) : F (d f) = 0 := by
    rw [show d f = _ from rfl, _root_.map_sum]
    apply Finset.sum_eq_zero
    intro j _
    exact neg_eq_zero.mp (LinearMap.congr_fun (h _) _)
  have ez := congrArg F eq
  rwa [map_sub,map_sub,map_smul,map_smul,kill,kill,sub_self,eq_comm,sub_eq_zero] at ez

end QINilpotent.PaperII.Weak
