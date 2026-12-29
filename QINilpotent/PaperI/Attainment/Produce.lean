module

public import QINilpotent.PaperI.Attainment.Fields

/-! Every admissible logarithm gives a change of gauge in the weak and strong formulations. -/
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
variable (h : F.Marked e S θ) (Q : Split D)

include h Q C

theorem Marked.changing (hx : Gauge e h.acts.spatial x) :
    ∃ Z : Change e S d, Z.θ = θ ∧ Realises Z.b x ∧
      (∀ a, PolyMoments μ (rep (Z.d a))) ∧ F.Twisted e x Z.ψ := by
  obtain ⟨b,hb⟩ := (realise x (fun f => hx.poly.all.linear f 2 (by simp))).exists
  obtain ⟨δ,hd,hm⟩ := hx.graph h.strong C.smooth hb
  have hb' := hx.poly.all.congr (hb.unique (rep_real b))
  have hm' := fun a => (hm a).all
  obtain ⟨ψ,hψ,_⟩ := h.velocity.exists_gauged h.strong hd hm' Q h.acts hb'
  have hψ' : F.Twisted e (rep b) ψ :=
    h.velocity.changed Q h.acts hb' h.strong hd hm' hψ
  exact ⟨⟨b,δ,θ,ψ,hd,hψ⟩,rfl,hb,hm,hψ'.congr ((rep_real _).unique hb)⟩

theorem Marked.twist (hx : Gauge e h.acts.spatial x) :
    ∃! α, F.Twisted e x α := by
  obtain ⟨Z,_,_,_,hz⟩ := h.changing D C Q hx
  exact ⟨Z.ψ,hz,fun _ s => s.unique hz⟩

theorem Marked.recover (hx : Gauge e h.acts.spatial x) (t : F.Twisted e x α) :
    ∃ Z : Change e S d, Z.θ = θ ∧ Z.ψ = α ∧ Realises Z.b x ∧
      ∀ a, PolyMoments μ (rep (Z.d a)) := by
  obtain ⟨Z,v,w,k,hz⟩ := h.changing D C Q hx
  exact ⟨Z,v,hz.unique t,w,k⟩

omit Q C [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem Marked.top : F.Attained e S ⊤ := by
  refine ⟨h.acts,fun _ => 0,θ,.const 0,fun a => ?_,fun _ => Eventually.of_forall fun _ => trivial⟩
  apply (h.velocity a).congr _ (ae_eq_refl _) (ae_eq_refl _)
  intro t
  apply Eventually.of_forall
  intro ω
  apply d.exp.injective
  simp [adjust,change_exp,d.zero]

end Cocycle

end QINilpotent.PaperI.Scaling
