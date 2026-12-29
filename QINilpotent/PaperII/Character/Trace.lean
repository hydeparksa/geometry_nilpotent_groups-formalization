module

public import QINilpotent.PaperII.Character.Volume

/-! The horizontal trace is a sum of degree-one tests. These and
the volume test are also used for the scalar compact case. -/
@[expose] public section
namespace QINilpotent.PaperII.Character
open Module Set Parity Bigrading
open scoped ContDiff

open Forms Variation Adapted Homology Retract
variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {x y : V} {s t : ℝ} {ι : Type} [Fintype ι] {b : Basis ι ℝ L}
    {w : ι → Parity.Degree} {P : Multiset Parity.Degree}
    {p : Parity.Degree} {z : Chain L (n+1)} {α : Form L (n+1)}
    {τ u : V ≃ₗ[ℝ] V} {J U : L →L[ℝ] L}
open Cartan
variable {P₁ : (L →L[ℝ] L) → ℝ} {η : ℝ}

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem test_sub {P Q : (L →L[ℝ] L) → ℝ} (f : HomologyTest e D P) (g : HomologyTest e D Q) :
    HomologyTest e D (P-Q) := by
  rw [sub_eq_add_neg,← neg_one_smul ℝ Q]
  exact f.add (g.smul (-1))

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ L] [IsTopologicalGroup G] [Fintype ι] in
theorem test_sum (s : Finset ι) (P : ι → (L →L[ℝ] L) → ℝ)
    (h : ∀ i, HomologyTest e D (P i)) : HomologyTest e D (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact HomologyTest.const 0
  | insert j s e ih =>
    rw [Finset.sum_insert e]
    exact (h j).add ih

omit [FiniteDimensional ℝ V] in
theorem first_test (H : Stratified e D i c) (x : V) (f : Dual ℝ V) :
    HomologyTest e D (fun A => f (H.first (A (i x)))) := by
  let α : Form L 1 := ContinuousAlternatingMap.ofSubsingleton ℝ L ℝ (0 : Fin 1)
    (f.comp H.first).toContinuousLinearMap
  let C := simple (fun _ : Fin 1 => i x)
  have hc : Cycle e C := by
    intro β
    rw [ce_scalar H,map_zero]
  have ha : Closed e α := by
    apply ContinuousAlternatingMap.ext
    intro v
    rw [ce_apply H,terms]
    change -_ = (0:ℝ)
    apply neg_eq_zero.mpr
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
    have d (z w : L) (u : Fin 0 → L) : α (Matrix.vecCons (e.ad z w) u) = 0 := by
      change f (H.first (e.ad z w)) = 0
      rw [H.first_ad,map_zero]
    rw [d,smul_zero]
  have wc : chainWeight e D 1 C := by
    intro r hr β
    rw [pow_one]
    change β (fun _ => D.linear e r (i x)) = r • β (fun _ => i x)
    simp_rw [H.linear_first hr]
    simpa using β.map_smul_univ (fun _ => r) (fun _ => i x)
  have wa : formWeight e D 1 α := by
    intro r hr
    apply ContinuousAlternatingMap.ext
    intro v
    change f (H.first (D.linear e r (v 0))) = r^1 • f (H.first (v 0))
    rw [H.first_scale hr,map_smul,pow_one]
  exact HomologyTest.coeff hc ha wc wa

noncomputable def trace (H : Stratified e D i c) (A : L →L[ℝ] L) :=
  LinearMap.trace ℝ V (H.first.comp (A.toLinearMap.comp i))

theorem trace_test (H : Stratified e D i c) : HomologyTest e D (trace H) := by
  let v := Module.finBasis ℝ V
  have eq : trace H = ∑ j, fun A : L →L[ℝ] L => v.coord j (H.first (A (i (v j)))) := by
    funext A
    rw [trace,LinearMap.trace_eq_matrix_trace ℝ v,Matrix.trace,Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [Matrix.diag_apply,LinearMap.toMatrix_apply]; rfl
  rw [eq]
  exact test_sum _ _ (fun j => first_test H (v j) (v.coord j))

theorem trace_eq (m : Realises H a A) : trace H A = LinearMap.trace ℝ V a.toLinearMap := by
  have e : H.first.comp (A.toLinearMap.comp i) = a.toLinearMap := by
    apply LinearMap.ext
    intro v
    rw [LinearMap.comp_apply,LinearMap.comp_apply,(lifts m).first,H.first_incl]
    rfl
  rw [trace,e]

end QINilpotent.PaperII.Character
