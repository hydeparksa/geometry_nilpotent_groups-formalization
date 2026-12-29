module

public import QINilpotent.PaperI.MovingLift.Compose
public import QINilpotent.PaperI.MovingOrdered.Mean

/-! Given the ordered moment identities, one fixed component suffices to handle both the quotient and the full first layer. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c} (P : Split C)

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)


variable {P Q} (Φ : Identification P Q)

variable {Z ι : Type*} [AddCommGroup Z] [Module ℝ Z]
    {τ : Triple (letters Q) Z} {f : Flag.Frame τ ι}
    [Fintype ι] {K : Type*} [TopologicalSpace K] [MeasurableSpace K] [CompactSpace K]
    [BorelSpace K] {σ : Measure K} [IsProbabilityMeasure σ]
    {A : K → Module.End ℝ (letters Q)} (cont : ∀ x, Continuous (fun k => A k x))
    (mom : OrderMoments f σ A) (lift : ∀ᵐ k ∂σ, Liftable Φ (A k))

include cont mom lift

theorem OrderMoments.observed {J : Module.End ℝ (letters Q)} (proj : Projects f J)
    (ok : ∀ᵐ k ∂σ, ∀ x ∈ τ.common, J (A k x) = J x) :
    ∃ B : L ≃ₗ[ℝ] M, (∀ x y, B (e.ad x y) = d.ad (B x) (B y)) ∧
      ∀ x, J (projection Q (B x)) = J (reading Φ x) := by
  have good : ∀ᵐ k ∂σ, Consistent f J (A k) :=
    ((mom.triangular cont).and ok).mono fun _ h => ⟨h.1,h.2⟩
  obtain ⟨k₀,co,h⟩ := (good.and lift).exists
  let U := LinearEquiv.ofBijective (A k₀) h.bijective
  have hu : Liftable Φ U.toLinearMap := h
  have hc : Consistent f J U.toLinearMap := co
  have tri := hc.inverse
  have det := tri.relative .one proj
  have rand := good.mono fun _ hk => tri.relative hk proj
  apply Liftable.restore Φ proj hu hc det
  apply mom.lift_expected cont proj tri.tri det rand
  exact (lift.and rand).mono fun _ h => Liftable.relative Φ proj hu h.1 h.2

theorem OrderMoments.mod_common :
    ∃ B : L ≃ₗ[ℝ] M, (∀ x y, B (e.ad x y) = d.ad (B x) (B y)) ∧
      ∀ x, projection Q (B x) - reading Φ x ∈ τ.common := by
  have he : ∀ᵐ k ∂σ, ∀ x ∈ τ.common, clean f (A k x) = clean f x :=
    (mom.triangular cont).mono fun _ hk x hx =>
      (clean_zero f (hk.common hx)).trans (clean_zero f hx).symm
  obtain ⟨B,hB,e⟩ := mom.observed Φ cont lift (clean_diff f) he
  refine ⟨B,hB,fun x => ?_⟩
  have h := clean_diff f (projection Q (B x) - reading Φ x)
  rwa [map_sub,e,sub_self,sub_zero] at h

theorem OrderMoments.full {U : Module.End ℝ (letters Q)}
    (same : ∀ᵐ k ∂σ, ∀ x ∈ τ.common, A k x = U x) :
    Liftable Φ 1 := by
  exact mom.observed Φ cont lift (J := 1) (fun x => by
    rw [one_apply_eq_self,sub_self]; exact τ.common.zero_mem) (mom.fixed cont same)

end QINilpotent.PaperI.Moving
