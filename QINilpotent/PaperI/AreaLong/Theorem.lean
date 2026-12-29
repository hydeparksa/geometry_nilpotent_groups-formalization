module

public import QINilpotent.PaperI.AreaLong.Rays
public import QINilpotent.PaperI.ExteriorLong.Kappa
public import QINilpotent.PaperI.ExteriorLong.Interface
public import QINilpotent.PaperI.AreaRows.Actual
public import QINilpotent.PaperI.AreaCurl.Physical
public import QINilpotent.PaperI.ExteriorSystem.Sheared

/-! Paper I §16. The desired long-letter derivative on the physical commuting pair. -/
@[expose] public section
namespace QINilpotent.PaperI.Exterior
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Loops
universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)} {F : Cocycle μ G d}
    {m : ℕ} {D : CentralFiltration d m} (Q : Split D) {c : ℕ} (C : CentralFiltration e c)
    (h : F.Marked e S θ) (mom : ∀ t, PolyMoments μ (rep (θ t)))
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
variable {n : ℕ} (hc : OnCompacts μ F.b)

include Q C h mom hc in
set_option maxHeartbeats 2400000 in
theorem thirdY :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (Mark.second I) U) (hn : Attains I θ)
      (p : Dual ℝ M) (_kill : ∀ a ∈ fourth I, p a = 0),
    let T := tensor V p
    let b := h.firstMap D C I hn
    let w := fun l => errorSize V l e S θ
    let J := b.DOver V C T.first
    ∀ (A : Ordered.Diagonal T (Fin n)), Inside T (b.D C) J w →
    (∃ f : Flag.Frame T (Fin (finrank ℝ U)),
      GroupPowers e (FirstMap.inner (avg θ) I) (V.p.comp (avg θ)) f w (b.D C) J) →
    (∀ X ∈ FirstMap.over (avg θ) V T.first,
      ∀ Z ∈ derived e (FirstMap.inner (avg θ) I), e.ad X Z = 0) →
    ∀ (K : SecondMark e I (avg θ)) (i : Fin n) (Y Z : L) (a : ℝ),
    Y ∈ FirstMap.inner (avg θ) I → V.p (avg θ Y) = A.s i →
    Z ∈ derived e (FirstMap.inner (avg θ) I) → psi V p (K.ref Z) = A.x i →
    4 < a → ⁅K.ref Y,K.ref Z⁆ = 0 →
    LongLetter C m Y Z a (Exterior.regular e S θ V (A.x i)) (integral_continuous h.strong) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn p kill T b w J A ins pow commute K i Y Z a hy mark hz read ha refComm
  have over : Y ∈ FirstMap.over (avg θ) V T.first := by
    refine ⟨hy,?_⟩
    change V.p (avg θ Y) ∈ T.first
    rw [mark]
    exact A.s_mem i
  have comm := commute Y over Z hz
  have eqRead : Loops.reader V p (K.ref Z) = A.x i := by
    rw [Loops.reader,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,
      LinearMap.comp_apply,V.kill _ (K.derived hz),map_zero,sub_zero,read]
  have bounds := inner_bounds (D := D) C h mom I V hn
  have raw (j : Fin n) : PowerOn (b.D C) (w (A.p j)) 1 :=
    (bounds.length _).intrinsic (C := C) (b.exp_mem C) zero_le_one fun x _ => bounds.raw _ x
  let s := a-1
  have hs : 3 < s := by unfold s; linarith
  have ha' : a = s+1 := by unfold s; ring
  intro k W v lc lm _ _ _ _ ν _ _ _ _ hν r σ
  let X : Bool → L := fun j => cond j Z Y
  let t := W.hom D lm (v.constr ℝ fun j => K.ref (X j))
  have hr : Continuous r := W.cont C lc _
  have ht : Continuous t := W.cont D lm _
  have l : Letters σ W.e (fun j => W.i (v j)) (fun j => cond j (2*s) a) :=
    weighted_letters W.substitution v _ (by rintro (_|_) <;> simp only [Bool.cond_true,
      Bool.cond_false] <;> linarith)
  have phys : ∀ j, ∀ u : ℝ, r (W.e.exp (u • W.i (v j))) = e.exp (u • X j) :=
    W.letter C lc v X
  have ref := W.letter D lm v (fun j => K.ref (X j))
  have hx (j : Bool) : X j ∈ FirstMap.inner (avg θ) I := by
    cases j
    · exact hy
    exact Areas.derived_le C (b.exp_mem C) hz
  have hN : d.ideal I.toSubmodule := fun _ _ ht => I.lie_mem ht
  have conc := (Cocycle.concentrated_iff D I).mpr hn
  have inner (g : W.G) : mean μ (θ (e.exp.symm (r g))) ∈ I.toSubmodule :=
    hom_in W.H v phys (b.exp_mem C) hx g
  have hy' (j : Bool) := K.inner (hx j)
  have image (g : W.G) : d.exp.symm (t g) ∈ I.toSubmodule :=
    hom_in W.H v ref (D.exp_mem hN.closedUnder) hy' g
  have he := second_reference D C W.H v phys I K ref
  let L₀ := onList Q C h hN conc hr inner ht image
  let R := potential Q I V p kill L₀
  let B := fun j => coefficients V p (K.ref (X j)) (rep (θ (X j)))
  let dir := fun j => Powers.direction Q C h hN conc hr inner ht image mom (hx j) (hy' j)
    (phys j) (ref j)
  have eq (j : Bool) : Equations R W.e (W.i (v j)) (B j) :=
    equations Q I V p kill L₀ (dir j)
  have agree (j : Bool) : (B j).i = V.p (avg θ (X j)) := K.agree _ _
  have rows (b' : Dual ℝ U) : R.row b' = Exterior.regular e S θ V b' ∘ r := by
    funext g
    apply Lp.ext
    have hh := V.kill _ (third_le _ (he g))
    rw [map_sub,sub_eq_zero] at hh
    exact (R.row_ae b' g).trans (physical_value (D := D) h I V hn b' (r g)
      (inner g) (d.exp.symm (t g)) (hh.symm.trans (K.agree V _))).symm
  have m₀ := Long.measured A C (b.exp_mem C) (C.exp_mem (b.over_closed V T.first))
    ins raw over hz hs ha' W.H v l phys (R := R) (by intro b' g q; rw [rows]; rfl)
  have k₀ := critical_area W.H v l C (b.exp_mem C) h.acts.spatial h.strong hr phys
    (eq false) (eq true) hy hz comm (by linarith) (by linarith)
    (ν := ν) (fun b' => ⟨_,_,actual_row D C h mom I V hn b',rows b'⟩)
  have passive : ∀ x ∈ T.first, ∀ g, R.k x g =ᵐ[μ] 0 := by
    intro x h₀ g
    filter_upwards [L₀.mem g] with ω hw
    exact psi_kill V p kill (comparison_mem D I V _ (image g) _ hw) h₀
  have priceEq (x : U) (g : W.G) (q : ℝ≥0∞) :
      size q ((R.second x).field g) = Loops.price e F K.ref V.p V.s (secondRow V p x) (r g) q := by
    rw [size,lp_ae _ ((R.second x).ae g)]
    apply lp_ae
    filter_upwards [L₀.mem g] with ω hw
    exact (compare_second D I V p kill _ (K.inner (inner g)) _ hw _ (image g) (he g) x).symm
  have second (j : Fin n) : RayPower W.e (fun x q => size q ((R.second (A.e j)).field x))
      (W.i (v true)) (Long.secondCost s / (2*s)) := by
    have hq := long_kappa Q C h mom hc I V hn p kill A ins pow K i Z hz read j _ (Long.time_room hs)
    simp only [RayPower,priceEq,phys]
    exact hq
  have refPhys : ∀ j, ∀ u : ℝ, t (W.e.exp (u • W.i (v j))) =
      d.exp (u • cond j (K.ref Z) (K.ref Y)) := by
    rintro (_|_) u
    · exact ref false u
    exact ref true u
  have cross (n : ℕ) : Crosses W.e (W.i (v false)) (W.i (v true)) (sample σ R.third.field n) := by
    intro g u w
    have hr' := scaled_order v l phys C.smooth comm n g u w
    have ht' := scaled_order v l refPhys D.smooth refComm n g u w
    apply Lp.ext
    refine ((R.third.ae _).trans ?_).trans (R.third.ae _).symm
    apply Eventually.of_forall
    intro ω
    change p (comparison d (V.s.comp V.p) (d.exp.symm (t _)) (F.b (r _) ω)) =
      p (comparison d (V.s.comp V.p) (d.exp.symm (t _)) (F.b (r _) ω))
    rw [hr',ht']
  have terms (j : Bool) := split_terms V p kill (hy' j) (dir j).hZ
  have u := Long.finish A W.H v l (eq false) (eq true) hs ha' i
    ((agree false).trans mark) ((agree true).trans (K.derived_zero V hz))
    (terms false) (terms true) k₀ cross m₀ passive second
  have heq : R.source W.e ν σ (reader V p (K.ref (X true))) =
      sampled W.e ν σ (Exterior.regular e S θ V (A.x i) ∘ r) ((integral_continuous h.strong).comp hr) := by
    change R.source W.e ν σ (reader V p (K.ref Z)) = _
    rw [eqRead]
    refine paired_congr (hF := sample_cont σ (R.regular _).continuous)
      (hU := sample_cont σ ((integral_continuous (e := e) (α := (eta V.p θ).flip (A.x i))
        h.strong).comp hr)) fun _ _ => ?_
    unfold sample
    rw [rows]
    rfl
  rw [heq] at u
  exact u

end QINilpotent.PaperI.Exterior
