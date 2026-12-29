module

public import QINilpotent.PaperI.ThresholdCuts.Symmetric

/-! The second sequence of cuts retains a finite prefix of strip types. Both sequences annihilate the mixed pairing of odd and even vectors. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold.Strips.Law
open Cuts Mark Examples.Heis
open scoped RealInnerProductSpace ENNReal
variable {R : ℕ → ℝ} (L : Law R)

theorem parity (M : Space L.S) (h : ∀ u, M.P (L.J u) = L.J (M.P u))
    (u v : Hilbert L.μ) (hu : ⇑u ∘ L.ι =ᵐ[L.μ] -⇑u) (hv : ⇑v ∘ L.ι =ᵐ[L.μ] ⇑v) :
    ⟪M.P u,v⟫ = 0 := by
  have a : L.J u = -u := Lp.ext (((L.J_apply u).trans hu).trans (Lp.coeFn_neg _).symm)
  have b : L.J v = v := Lp.ext ((L.J_apply v).trans hv)
  have eq := L.J_iso (M.P u) v
  rw [← h,a,b,map_neg,inner_neg_left] at eq
  linarith

theorem reflect_zero (j : ℕ) (u v : Hilbert L.μ)
    (hu : ⇑u ∘ L.ι =ᵐ[L.μ] -⇑u) (hv : ⇑v ∘ L.ι =ᵐ[L.μ] ⇑v) :
    ⟪(L.standard j).P u,v⟫ = 0 := L.parity _ (L.J_standard j) u v hu hv

theorem modified (ge : ∀ i, 1 ≤ R i) (irr : ∀ i j, i ≠ j → Irrational (R i / R j)) :
    ∃ P : ℕ → Space L.S, Common e P ∧
      (∀ j, ∃ k, (P j).W ≤ (L.standard k).W) ∧
      (∀ j k (u v w : Hilbert L.μ), L.S.T (e.exp ((2*Real.pi*R k) • X)) u = u →
        L.S.HasD e X v w → ⟪(P j).P u,w⟫ = if k < j then ⟪u,w⟫ else 0) ∧
      (∀ j (u v : Hilbert L.μ), ⇑u ∘ L.ι =ᵐ[L.μ] -⇑u →
        ⇑v ∘ L.ι =ᵐ[L.μ] ⇑v → ⟪(P j).P u,v⟫ = 0) :=
  ⟨L.altered,L.altered_common ge irr,fun j => ⟨_,L.sub j⟩,L.altered_pair ge irr,
    fun j => L.parity _ (L.J_altered j)⟩

end Threshold.Strips.Law

end QINilpotent.PaperI
