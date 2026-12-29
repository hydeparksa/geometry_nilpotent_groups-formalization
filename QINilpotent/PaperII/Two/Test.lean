module

public import QINilpotent.PaperII.Two.Estimate
public import QINilpotent.PaperII.Two.Data

/-! Form the linear combination of homology tests and evaluate it on
either component with positive full determinant. -/
@[expose] public section
namespace QINilpotent.PaperII.Two
open Module Set Bigrading Character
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
    {F Q : (L →L[ℝ] L) → ℝ}
    {r : Exponents} {δ M : ℝ} {v : Basis (Fin 2) ℝ V}

noncomputable def combined (H : Stratified e D i c) (r : Exponents) (δ M : ℝ)
    (F Q : (L →L[ℝ] L) → ℝ) (A : L →L[ℝ] L) :=
  r.test δ M A.det (Character.trace H A) (F A) (Q A)

theorem Data.test (h : Data H x y r η F Q) (δ M : ℝ) :
    HomologyTest e D (combined H r δ M F Q) := by
  have b := det_test H
  have o := HomologyTest.const (e := e) (D := D) 1
  have l : HomologyTest e D (fun A => r.lower A.det (F A)) := by
    simp only [Exponents.lower,div_eq_inv_mul]
    exact (test_sub (h.first.test.smul ((r.d:ℝ)-1)) (b.smul ((r.k:ℝ)-1))).smul (r.d-r.k:ℝ)⁻¹
  have u : HomologyTest e D (fun A => r.upper A.det) := by
    simp only [Exponents.upper,div_eq_inv_mul]
    exact o.add ((test_sub b o).smul (r.d:ℝ)⁻¹)
  have t := (test_sub (o.add u) (trace_test H)).smul 2
  have g := test_sub (test_sub h.second.test (.const 2)) ((test_sub l o).smul (2*r.mean))
  exact t.add ((g.add ((test_sub u l).smul (r.cost δ M))).smul (r.gain δ)⁻¹)

theorem Data.bound (h : Data H x y r η F Q) (m : Realises H a A) (d : 0 < A.det)
    (hd : 0 < δ) (hs : δ ≤ |s|) (ht : δ ≤ |t|) (au : |s| ≤ M) (bt : |t| ≤ M)
    (c : (a x = s • x ∧ a y = t • y) ∨ (a x = s • y ∧ a y = t • x)) :
    s^2+t^2+2-2*LinearMap.trace ℝ V a.toLinearMap ≤ combined H r δ M F Q A := by
  have ns := abs_pos.mp (hd.trans_le hs)
  have nt := abs_pos.mp (hd.trans_le ht)
  have e := h.volume m ns nt c
  rw [abs_of_pos d] at e
  rw [combined,trace_eq m,e]
  rcases c with ⟨k,l⟩|⟨k,l⟩
  · rw [h.first.diag m ns nt k l,h.second.diag m ns nt k l]
    simpa only [r.sign_one,one_mul] using r.estimate (ε:=1) (.inl rfl) hd hs ht au bt
      (LinearMap.trace ℝ V a.toLinearMap)
  rw [h.first.anti m ns nt k l,h.second.anti m ns nt k l]
  exact r.estimate h.sign hd hs ht au bt _

theorem Data.zero (h : Data H x y r η F Q) (v : Basis (Fin 2) ℝ V) (δ M : ℝ) :
    combined H r δ M F Q 1 = 0 := by
  have k (x : V) : (1 : V ≃ₗ[ℝ] V) x = (1:ℝ) • x := (one_smul ℝ x).symm
  have e : Character.trace H 1 = 2 := by
    rw [trace_eq (Homology.identity H)]
    change LinearMap.trace ℝ V LinearMap.id = _
    rw [LinearMap.trace_id,finrank_eq_card_basis v,Fintype.card_fin]
    norm_num
  have d : (1 : L →L[ℝ] L).det = 1 := LinearMap.det_id
  rw [combined,e,d,h.first.diag (Homology.identity H) one_ne_zero one_ne_zero (k x) (k y),
    h.second.diag (Homology.identity H) one_ne_zero one_ne_zero (k x) (k y)]
  simpa [Exponents.pair,show (1:ℝ)+1 = 2 by norm_num] using r.test_one δ M

end QINilpotent.PaperII.Two
