module

public import QINilpotent.PaperI.ScaleDyadic.Half

/-! An arbitrary deterministic limit of lower coordinates annihilates the forcing term. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {Ω G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ExpChart H M}

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace G]
    {m : ℕ} {D : CentralFiltration d m}
    [FiniteDimensional ℝ M] [IsProbabilityMeasure μ]

namespace Cocycle
variable (F : Cocycle μ G d) (Q : Split D)
variable (e : ExpChart G L)
variable {x : L} {a : M} {i : ℕ}

theorem error_limit
    (h : MomentLimit μ (atTop ×ˢ 𝓝 x) (fun z : ℕ × L => F.low Q e i z.1 z.2) a) :
    MomentLimit μ (atTop ×ˢ 𝓝 x) (fun z : ℕ × L => F.error Q e i z.1 z.2) 0 := by
  have v := h.shift (σ := fun z => F.shift (atRay e z.1 z.2)) (fun _ => F.mp _)
  have t : MomentLimit μ (atTop ×ˢ 𝓝 x) (fun z : ℕ × L => fun _ => dy z.1) 0 :=
    .deterministic (dy_small.comp tendsto_fst)
  have hv := t.pair (h.pair v)
  have ht := PolynomialMap.linear (LinearMap.fst ℝ ℝ (M × M))
  have hm := PolynomialMap.linear (LinearMap.snd ℝ ℝ (M × M))
  have r := hv.poly (Q.poly_cross i ht
    (hm.map (LinearMap.fst ℝ M M)) (hm.map (LinearMap.snd ℝ M M)))
  change MomentLimit μ _ _ (Q.cross i 0 a a) at r
  rwa [Q.diagonal] at r

theorem piece_gain (hF : F.LocallyBounded) (hi : 0 < i)
    (h : MomentLimit μ (atTop ×ˢ 𝓝 x) (fun z : ℕ × L => F.low Q e i z.1 z.2) a) :
    MomentLimit μ (atTop ×ˢ 𝓝 x) (fun z : ℕ × L => F.piece Q e i z.1 z.2) 0 := by
  refine MomentLimit.zero_iff.mpr ⟨Eventually.of_forall (fun _ => F.piece_mem Q e _ _ _),
    fun p hp ht => ?_⟩
  exact contract (a := fun n y => lpNorm (F.piece Q e i n y) p μ)
    (b := fun n y => lpNorm (F.error Q e i n y) p μ) (fun _ _ => lpNorm_nonneg)
    (fun n => F.ray_bounded Q e hF n i x hp ht) (fun n y => F.piece_step Q e hi n y hp ht)
    ((MomentLimit.zero_iff.mp (F.error_limit Q e h)).2 p hp ht)

end Cocycle

end QINilpotent.PaperI.Scaling
