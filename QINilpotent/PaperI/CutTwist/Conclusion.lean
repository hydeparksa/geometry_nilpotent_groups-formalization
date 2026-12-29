module

public import QINilpotent.PaperI.CutTwist.Solve

/-! Paper I §2, le:cuts. Common scalar orthogonal projections and cut exactness, including uniqueness. -/
@[expose] public section
namespace QINilpotent.PaperI.Cuts
open Module Set
open Filter Topology PaperII.Weak
open scoped RealInnerProductSpace ContDiff

universe u

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E}
variable [CompleteSpace E]
variable [FiniteDimensional ℝ L]

theorem Common.exactness (law : smoothLaw e) {P : ℕ → Space S} (h : Common e P)
    (j : ℕ) {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (s : Rows e V) (α : L →ₗ[ℝ] V →ₗ[ℝ] E) (ha : s.Closed S α) :
    ∃! p : V →ₗ[ℝ] E, (∀ v, (P j).P (p v) = p v) ∧
      ∀ a v, S.HasD e a (p v) ((P j).P (α a v) + p (s.s a v)) := by
  obtain ⟨p,hp,hu⟩ := Rows.solve law (h.cut j) ha
  exact ⟨p,⟨fun v => (P j).eq (hp v).1,fun a v => (hp v).2 a⟩,
    fun q hq => hu q (fun v => ⟨hq.1 v ▸ (P j).mem (q v),fun a => hq.2 a v⟩)⟩

omit [FiniteDimensional ℝ L] in
theorem Common.centred {P : ℕ → Space S} (h : Common e P)
    {x : E} (hx : x ∈ (Space.fixed S ⊤).Wᗮ) :
    Tendsto (fun j => (P j).P x) atTop (𝓝 x) := by
  simpa only [(Space.fixed S ⊤).kill hx,sub_zero] using h.strong x

theorem le_cuts {c : ℕ} (C : CentralFiltration e c) (S : Action G E) (hS : S.Strong) :
    ∃ P : ℕ → Space S, Common e P ∧
      ∀ (j : ℕ) (V : Type*) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
        (s : Rows e V) (α : L →ₗ[ℝ] V →ₗ[ℝ] E), s.Closed S α →
          ∃! p : V →ₗ[ℝ] E, (∀ v, (P j).P (p v) = p v) ∧
            ∀ a v, S.HasD e a (p v) ((P j).P (α a v) + p (s.s a v)) := by
  obtain ⟨P,hP⟩ := exists_common C hS
  exact ⟨P,hP,fun j _ _ _ _ => hP.exactness C.smooth j⟩

end QINilpotent.PaperI.Cuts
