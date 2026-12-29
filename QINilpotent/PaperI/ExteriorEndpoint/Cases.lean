module

public import QINilpotent.PaperI.ExteriorEndpoint.Actions

/-! The three choices of lengths and derived letter in the proof of th:third. The same exterior length works for every block. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Cuts Mark Detection Scaling Areas Transfer Powers Traces Transport Geometry Ordered Loops
open scoped Classical
universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)} {B : Cocycle μ G d}
    {m : ℕ} {D : CentralFiltration d m} (Q : Split D) {c : ℕ} (C : CentralFiltration e c)
    (h : B.Marked e S θ) (mom : ∀ t, PolyMoments μ (rep (θ t)))
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {n : ℕ}

include Q C h mom

theorem run_cases :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (Mark.second I) U) (hn : Attains I θ)
      (p : Dual ℝ M) (_kill : ∀ a ∈ fourth I, p a = 0),
    let T := tensor V p
    let b := h.firstMap D C I hn
    let w := fun l => errorSize V l e S θ
    let J := b.DOver V C T.first
    ∀ (A : Ordered.Diagonal T (Fin n)), Inside T (b.D C) J w →
    Central I → (∀ a v, V.act (avg θ) a v ∈ T.first) →
    ∀ K : SecondMark e I (avg θ), LongRows C m V p A h.strong K →
    ∀ (X : L) (r : ℝ), 1 < r → r ≤ 3 →
    (∀ j, RayPower e (w (A.x j)) X (17/12/r)) →
    ∀ i, Signal.Result e S ((eta V.p θ).flip (A.x i)) X r := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V hn p kill T b w J A ins hc image K long
  have good (x : L) : Well (fluct (θ x)) := fun l =>
    (PolyMoments.rows _).mp (mom x).fluctuation l
  have mc := h.mc D C
  have sig := row_signal C mc hn h.stationary good h.strong h.acts.spatial image A
  intro X r hr le hx i
  have h₀ := zero_lt_one.trans hr
  obtain ⟨q⟩ := measuring V p kill A hc image X i
  obtain ⟨Y,hy⟩ := b.marking_onto V (A.s i)
  obtain ⟨E,he⟩ := b.marking_onto V (A.e i)
  change V.p (avg θ Y.val) = A.s i at hy
  change V.p (avg θ E.val) = A.e i at he
  obtain ⟨hz,read⟩ := simple V p kill A i K E.property he Y.property hy
  let f := regular e S θ V (A.x i)
  have hf : Continuous f := integral_continuous h.strong
  have onX (a : ℝ) (ha : 4 < a) (len : r+2 ≤ a) (ht : r * (q.k+1:ℝ) ≤ a+1)
      (deg : q.coeff ≠ 0 → a = r*q.k+3) : PairRelation C m X Y r a f hf q.k q.coeff :=
    q.thirdX kill mc hn h.stationary good Y.property h.strong hc image C b ins hy
      h.acts.spatial ha le len h₀ ht deg hx m
  have h₁ : 1 ≤ (q.k:ℝ) := by exact_mod_cast q.pos
  have scale : r ≤ r*q.k := le_mul_of_one_le_right h₀.le h₁
  by_cases zero : q.coeff = 0
  · have vac (a : ℝ) : q.coeff ≠ 0 → a = r*q.k+3 := fun ne => (ne zero).elim
    by_cases one : q.k = 1
    · have eq : PairRelation C m X Y r 5 f hf q.k q.coeff := onX 5 (by norm_num) (by linarith)
        (by rw [one,Nat.cast_one]; linarith) (vac _)
      rw [zero] at eq
      have win := first_window Q C h mom I V hn p kill A ins i Y Y.property hy E E.property he
        ((sig i).additive C) (long i Y _ _ Y.property hy hz read (by norm_num))
      exact (sig i).first C hr (by norm_num : (0:ℝ) < 5) eq.pure win
    have hk : 2 ≤ q.k := by have := q.pos; omega
    obtain ⟨F,hF,fx,hz',read'⟩ :=
      bottom V p kill A b hc image X i q K (inner_derived D C h I V hn) hk
    let t := A.p i (V.p (avg θ F))
    let R := F - t • Y.val
    have hR : R ∈ FirstMap.inner (avg θ) I :=
      Submodule.sub_mem _ hF (Submodule.smul_mem _ t Y.property)
    have mark : V.p (avg θ R) ∈ both A i := by
      rw [show R = F - t • Y.val from rfl,map_sub,map_smul,map_sub,map_smul,hy]
      exact split A i fx
    let a := r*q.k+2
    have ha : 4 < a := by
      have h₂ : (2:ℝ) ≤ q.k := by exact_mod_cast hk
      unfold a
      linarith [mul_le_mul_of_nonneg_left h₂ h₀.le]
    have eq : PairRelation C m X Y r a f hf q.k q.coeff := onX a ha (by unfold a; linarith) (by unfold a; linarith) (vac a)
    have hy' : LongLetter C m Y ((e.ad X ^ q.k) F) a f hf := long i Y _ a Y.property hy hz' read' ha
    have hR' : PairPower C m R Y a a f hf := thirdJ Q C h mom I V hn p kill A ins i Y Y.property hy R hR mark a (by linarith)
    have lay : Layout e X Y.val R r a ((e.ad X ^ q.k) F) Y.val a a := by
      have d := Layout.middle (e := e) (X := X) (Y := Y.val) (R := R)
        (b := r) (a := a) q.k t (by unfold a; ring)
      rwa [show R + t • Y.val = F from sub_add_cancel _ _] at d
    exact (sig i).triple C hr (by linarith) le (by linarith) lay eq hy' hR'
  let a := r*q.k+3
  have ha : 4 < a := by unfold a; linarith
  have eq : PairRelation C m X Y r a f hf q.k q.coeff := onX a ha (by unfold a; linarith) (by unfold a; linarith) (fun _ => rfl)
  obtain ⟨_,cuts⟩ := h.cuts C
  obtain ⟨R⟩ := Mark.transport C D h.stationary I V mc hn
  have hE : PairPower C m E X (r*q.k+1) r f hf := q.thirdE mc hn h.stationary good E.property h.strong image C h.acts.spatial h₀
    zero cuts R m
  have hy' : LongLetter C m Y (e.ad E Y) a f hf := long i Y _ a Y.property hy hz read ha
  have lay : Layout e X Y.val E.val r a (e.ad E.val Y.val) X (r*q.k+1) r :=
    .last _ (by unfold a; ring)
  exact (sig i).triple C hr (by linarith) le (by positivity) lay eq hy' hE

end Exterior

end QINilpotent.PaperI
