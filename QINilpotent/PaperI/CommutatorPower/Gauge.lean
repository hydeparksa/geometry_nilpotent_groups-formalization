module

public import QINilpotent.PaperI.CommutatorPower.Theorem

/-! The hypotheses of the conjugation lemma persist under every admissible gauge. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
variable [IsTopologicalGroup H] {m : ℕ} (D : CentralFiltration d m)
variable [IsProbabilityMeasure μ]
variable [IsTopologicalGroup G] [FiniteDimensional ℝ L] {c : ℕ} (C : CentralFiltration e c)
namespace Cocycle
variable {F : Cocycle μ G d}
variable {x y : Ω → M} {α β : L →ₗ[ℝ] Values M (Hilbert μ)}
    {N J : Submodule ℝ M}
variable (h : F.Marked e S θ) (mom : ∀ a, PolyMoments μ (rep (θ a)))
    (hx : Gauge e h.acts.spatial x) (s : F.Twisted e x α)

include h C D hx s in
theorem Marked.after_gauge :
    ∃ B : Cocycle μ G d, B.Marked e S α ∧ ∀ g, B.b g =ᵐ[μ] F.adjust x g := by
  obtain ⟨Q⟩ := split_exists D
  obtain ⟨Z,hθ,hψ,hb,hd⟩ := h.recover D C Q hx s
  have hm := hx.poly.congr (hb.unique (rep_real _))
  have hk : F.Marked e S Z.θ := hθ.symm ▸ h
  refine ⟨h.acts.change Q hm.all,?_,fun g => ?_⟩
  · rw [← hψ]
    exact hk.change D Q hm.all (fun a => (hd a).all)
  · have eq := (rep_real Z.b).unique hb
    filter_upwards [eq,(F.mp g).quasiMeasurePreserving.ae_eq_comp eq] with ω he he'
    change changeLog d (rep Z.b ω,_,rep Z.b (F.shift g ω)) = _
    rw [he,show rep Z.b _ = _ from he']
    rfl

include h C D hx s mom in
theorem Marked.after_moments (a : L) : PolyMoments μ (rep (α a)) := by
  obtain ⟨Q⟩ := split_exists D
  obtain ⟨Z,hθ,hψ,hb,hd⟩ := h.recover D C Q hx s
  have hm := hx.poly.congr (hb.unique (rep_real _))
  rw [← hψ]
  exact PolyMoments.gauged Q (Z.gauged a) hm (hd a) (by rw [hθ]; exact mom a)

end Cocycle

end QINilpotent.PaperI.Scaling
