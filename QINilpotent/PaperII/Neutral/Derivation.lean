module

public import QINilpotent.PaperII.Neutral.Logarithm

/-! The logarithm is a derivation on the subalgebra and the maximal weight is its positive trace. -/
@[expose] public section
namespace QINilpotent.PaperII.Neutral
open Module Forms Homology Cut Set
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {m n s : ℕ} {x y : L} {M N P : Submodule ℝ L}
    {C : Chain L n} {u : Fin n → L} {p : Fin s → L}
    {G V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    {A : L →L[ℝ] L} {r t : ℝ} {w : Fin s → ℝ} {W : Submodule ℝ L}

variable {X : End ℝ L} {a : V ≃ₗ[ℝ] V}

theorem IsLog.derivation (l : IsLog A M X) (m : Variation.Realises H a A)
    (d : Diagonal e i A M) (s : FlagVolume.Stable e M) (hx : x ∈ M) (hy : y ∈ M) :
    X (e.ad x y) = e.ad (X x) y + e.ad x (X y) := by
  let R (u v : L) := X (e.ad u v) = e.ad (X u) v + e.ad u (X v)
  refine Submodule.span_induction (p := fun u _ => R u y) ?_ ?_ ?_ ?_ (d hx)
  · rintro u ⟨hu,_,r,_,he⟩
    refine Submodule.span_induction (p := fun v _ => R u v) ?_ ?_ ?_ ?_ (d hy)
    · rintro v ⟨hv,_,t,_,hf⟩
      unfold R
      rw [l (s _ hu _ hv) (ad_eig m he hf),l hu he,l hv hf,map_smul e.ad,
        smul_apply,map_smul,add_smul]
    · simp [R]
    · intro v z _ _ hv hz
      unfold R at *
      rw [map_add,map_add,map_add,map_add,map_add,hv,hz,add_add_add_comm]
    · intro t v _ hv
      unfold R at *
      rw [map_smul,map_smul,map_smul,map_smul,map_smul,hv,smul_add]
  · simp [R]
  · intro u v _ _ hu hv
    unfold R at *
    simp only [map_add,add_apply,hu,hv,add_add_add_comm]
  · intro t u _ hu
    unfold R at *
    rw [map_smul e.ad,smul_apply,map_smul,map_smul,map_smul e.ad,smul_apply,
      smul_apply,hu,smul_add]

omit [FiniteDimensional ℝ L] in
theorem IsLog.positive_trace (l : IsLog A M X) {b : Basis (Fin s) ℝ P}
    (h : Positive A (P.subtype ∘ b) w) (hm : P ≤ M) :
    ∃ hp : ∀ x ∈ P, X x ∈ P, LinearMap.trace ℝ P (X.restrict hp) = ∑ j, w j := by
  have he (j) : X (P.subtype (b j)) = w j • P.subtype (b j) :=
    l (hm (b j).property) (h.eigen j)
  have hp : ∀ x ∈ P, X x ∈ P := by
    intro x hx
    suffices frame (P.subtype ∘ b) ≤ P.comap X by rw [frame_basis] at this; exact this hx
    apply frame_le
    intro j
    change X (P.subtype (b j)) ∈ P
    rw [he]
    exact P.smul_mem _ (b j).property
  refine ⟨hp,?_⟩
  rw [LinearMap.trace_eq_matrix_trace ℝ b,Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  have z : X.restrict hp (b j) = w j • b j := Subtype.ext (he j)
  simp [Matrix.diag_apply,LinearMap.toMatrix_apply,z]

end QINilpotent.PaperII.Neutral
