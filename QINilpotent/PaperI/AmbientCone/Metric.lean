module

public import QINilpotent.PaperI.AmbientCone.Limit

/-! Both Lipschitz bounds on the ambient Carnot groups have constants independent of the family. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

open Scaling
variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c}
    (P : Split C)
variable {I : Type*} {l : Ultrafilter I} {t : I → ℝ} (ht : Tendsto t (l : Filter I) (𝓝[>] 0))
    {u v : I → G} {x y : L}
variable {P}
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m}
    {Q : Split D} {a b : I → H} {z w : M} {A J R : ℝ≥0}
variable {f : I → G → H} (hf : ∀ j, Comparison P Q A J R (f j))
variable {B : L ≃ M} {l' : Filter I} (h : Cone P Q l' t f A J B)

noncomputable def points (P : Split C) (Q : Split D) (B : L ≃ M) : P.Point ≃ Q.Point :=
  P.coord.symm.toEquiv.trans (B.trans Q.coord.toEquiv)

include h

theorem Cone.one : points P Q B 1 = 1 :=
  congrArg Q.coord h.based

theorem Cone.bilip :
    let _ := (graded P).metric
    let _ := (graded Q).metric
    LipschitzWith A (points P Q B) ∧ LipschitzWith J (points P Q B).symm := by
  let _ := (graded P).metric
  let _ := (graded Q).metric
  refine ⟨LipschitzWith.of_dist_le_mul fun x y => h.upper x.log y.log,
    LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have he := h.lower (B.symm x.log) (B.symm y.log)
  rw [B.apply_symm_apply,B.apply_symm_apply] at he
  exact he

omit h in
theorem word_limit (P : Split C) (Q : Split D) {S : Set G} {T : Set H}
    (b : IsCompact S) (b₁ : S ∈ 𝓝 (1 : G))
    (d₀ : IsCompact T) (d₁ : T ∈ 𝓝 (1 : H)) (K : ℕ) :
    ∃ A J : ℝ≥0, ∀ (l : Ultrafilter I) (t : I → ℝ), Tendsto t (l : Filter I) (𝓝[>] 0) →
      ∀ f : I → G → H, (∀ j, WordQI S T K (f j)) → ∃ B, Cone P Q l t f A J B := by
  obtain ⟨a,j,_,hh⟩ := comparison P Q b b₁ d₀ d₁ K
  exact ⟨a,j,fun _ _ ht f hf => limit_exists ht (fun i => hh (f i) (hf i))⟩

end QINilpotent.PaperI.Geometry
