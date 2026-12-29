module

public import QINilpotent.PaperI.ExteriorReverse.Powers
public import QINilpotent.PaperI.ExteriorReverse.Continuity
public import QINilpotent.PaperI.ExteriorWeight.Pair

/-! Repeated substitution of the reversed first derivatives on the pair.
Only the terminal multiple of the regular row has to be identified. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Cuts Mark Scaling Areas Transfer
open scoped RealInnerProductSpace
universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)} {R : FourthAction S}
    {X Y : L} {u : Fourth μ} {d : L →ₗ[ℝ] Fourth μ}
open Detection Loops Transport
variable {M U : Type*} [LieRing M] [LieAlgebra ℝ M] [FiniteDimensional ℝ M]
    [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
    {I : LieIdeal ℝ M} {V : Piece I (Mark.second I) U} {p : Dual ℝ M}
    {n : ℕ} {A : Ordered.Diagonal (Detection.tensor V p) (Fin n)} {i : Fin n}
    (m : Measurement V p A (Mark.avg θ) X i)
    (kill : ∀ a ∈ Detection.fourth I, p a = 0)
    (mc : MC e S θ) (hn : Attains I θ)
    (hs : Stationary S) (law : smoothLaw e)
    (good : ∀ z, Well (fluct (θ z)))
variable (hy : Y ∈ FirstMap.inner (Mark.avg θ) I)
    {r : ℝ} (pass : V.p (Mark.avg θ Y) - r • A.s i ∈ (Detection.tensor V p).common)
    (strong : S.Strong) (hc : Central I)
    (image : ∀ a v, V.act (Mark.avg θ) a v ∈ (Detection.tensor V p).first)
variable {c : ℕ} (C : CentralFiltration e c)
variable {H W : Type*} [Group H] [MetricSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {d : ExpChart H W}
    [MeasurableSpace H] [BorelSpace H] {ν : Measure H} [IsHaarMeasure ν]
    [SFinite ν] [ν.IsMulRightInvariant] [ν.IsInvInvariant]
    [MeasurableSpace W] [BorelSpace W]
    {σ : DyadicLaw H} {π : H →* G} {Q : W} {a b d₀ q : ℝ} (P : Spatial S)
    (hπ : Continuous π) (t : Shrinks σ d d₀ q) (dlaw : smoothLaw d)
    (hν : IsAddHaarMeasure (ν.map d.exp.symm))
    [LieModule.IsNilpotent M M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : E →ₗ[ℝ] W} {δ : Dilations H} {c' : ℕ} (T : Stratified d δ l c')
    {P' : W} (x : Corresponds d σ π e P' X b)
    (y : Corresponds d σ π e Q Y (b*m.k+1))
    (h₀ : 0 < b) (coeff : m.coeff ≠ 0)
    {cut : ℕ → Space S} (common : Common e cut)
    (J : Parallel e (mc.rho hs C.smooth hn V).rows)
namespace Measurement

include good hy strong image P hπ t hν x y h₀ coeff common

theorem reverse_list (J : Parallel e (mc.rho hs C.smooth hn V).rows) :
    ∃ B : ℕ, High (Square μ) (ν.map d.exp.symm)
      ((D (stratifiedLaw T) Q ^ (B+1)) (atHeight 1
        (sampled d ν σ (regular e S θ V (A.x i) ∘ π) ((integral_continuous strong).comp hπ)))) := by
  let r (n : ℕ) := π ∘ σ.act n
  have hr (n : ℕ) : Continuous (r n) := hπ.comp (σ.cont _)
  let law := stratifiedLaw T
  let Z (l : Dual ℝ U) (g : G) := J.m (eta V.p θ) S g l
  let H (j : ℕ) := m.ℓ.comp (V.act (Mark.avg θ) X ^ j)
  have cZ (j : ℕ) : Continuous (Z (H j)) := reverse_continuous J strong _ _
  let w (j : ℕ) : Family d μ := pulled ν r hr (cZ j)
  have he (l : Dual ℝ U) (v : L) : High (Square μ) (ν.map d.exp.symm)
      (pulled (d' := d) ν r hr (strong (eta V.p θ v l))) :=
    (t.tested_single (pullStrong strong hπ) (pullSpatial P π) law hν
      (speed_moments good V v l)).high
  have base : High (Square μ) (ν.map d.exp.symm)
      (D law Q (atHeight (b*m.k+1) (w 0))) := by
    convert he (H 0) Y using 1
    symm
    rw [← atHeight_D]
    refine pulled.derivative ν law r hr (cZ 0) _ (e := e) (Y := Y) (fun g => ?_) y.scaled
    have hh := mc.physical hs C.smooth hn V common J strong g Y (H 0)
    have hz : (H 0).comp (V.act (Mark.avg θ) Y) = 0 :=
      LinearMap.ext fun v => by rw [LinearMap.comp_apply,FirstMap.action_zero V hy,map_zero]; rfl
    rw [hz] at hh
    change HasDerivAt _ (_ - J.reverse strong (eta V.p θ) g 0) _ at hh
    rw [map_zero,sub_zero] at hh
    exact hh
  have step (j : ℕ) : High (Square μ) (ν.map d.exp.symm)
      (w (j+1) + atHeight b (D law P' (w j))) := by
    have h := pulled.derivative ν law r hr (cZ j) ((strong (eta V.p θ X (H j))).sub (cZ (j+1)))
      (e := e) (Y := X) (fun g => by
        have hh := mc.physical hs C.smooth hn V common J strong g X (H j)
        unfold H at *
        rw [pow_succ]
        exact hh) x.scaled
    rw [pulled.sub ν r hr (strong (eta V.p θ X (H j))) (cZ (j+1))] at h
    change High _ _ (_ + atHeight b (D law P' (pulled ν r hr (cZ j))))
    rw [← h,add_sub_cancel]
    exact he _ _
  have last : Z (H m.k) = m.coeff • regular e S θ V (A.x i) := by
    change Z (m.ℓ.comp (_ ^ m.k)) = _
    rw [m.terminal]
    funext g
    change J.reverse strong (eta V.p θ) g (m.coeff • A.x i) = _
    rw [map_smul]
    exact congrArg (m.coeff • ·)
      (mc.row_integral hs C.smooth hn V J g (A.x i) (regular_zero V p A _ image i))
  have hl := reverse_powers T w h₀.le base step
  apply reverse_scale T m.coeff coeff
  have eq := pulled.eq (d' := d) ν r hr (h := cZ m.k)
    (w := (integral_continuous strong).const_smul m.coeff) last
  rw [pulled.scale ν r hr (integral_continuous strong)] at eq
  change w m.k = _ at eq
  rw [eq] at hl
  exact hl

end Measurement

end Exterior

end QINilpotent.PaperI
