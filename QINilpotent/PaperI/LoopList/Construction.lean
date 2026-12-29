module

public import QINilpotent.PaperI.LoopList.Reference
public import QINilpotent.PaperI.PowerMark.Theorem

/-! Comparison potentials on arbitrary finite inner lists, including those which do not span. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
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
variable {A : Type*} [Group A] [MetricSpace A] [IsTopologicalGroup A]
    {W P ι : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype ι]
    {a : ExpChart A W} {i : P →ₗ[ℝ] W} {δ : Dilations A} {k : ℕ}
    (J : Stratified a δ i k) (v : Basis ι ℝ P)
    {r : A →* G} {s : A →* H} {X : ι → L}
    (phys : ∀ j, ∀ t : ℝ, r (a.exp (t • i (v j))) = e.exp (t • X j))
    (hr : Continuous r) (hs : Continuous s)

include Q C h mom J phys hr hs in
set_option maxHeartbeats 800000 in
theorem trial :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (_hn : Attains I θ)
      (M₀ : SecondMark e I (avg θ)) (p : Dual ℝ M) (_kill : ∀ a ∈ fourth I, p a = 0)
      (_hx : ∀ j, X j ∈ FirstMap.inner (avg θ) I)
      (_mark : ∀ j, ∀ t : ℝ, s (a.exp (t • i (v j))) = d.exp (t • M₀.ref (X j))),
    Nonempty (Trial (action S r) a (fun j => i (v j))
      (fun j => V.p (avg θ (X j))) (fun j => reader V p (M₀.ref (X j))) (tensor V p)
      (fun l g => Scalar.integral e S ((eta V.p θ).flip l) (r g))
      (fun x g => price e F M₀.ref V.p V.s (secondRow V p x) (r g))) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn M₀ p kill hx mark
  have b := h.firstMap D C I hn
  have hN : d.ideal I.toSubmodule := fun _ _ ht => I.lie_mem ht
  have hc := (Cocycle.concentrated_iff D I).mpr hn
  have inner (g : A) : mean μ (θ (e.exp.symm (r g))) ∈ I.toSubmodule :=
    hom_in J v phys (b.exp_mem C) hx g
  have hy (j : ι) := M₀.inner (hx j)
  have image (g : A) : d.exp.symm (s g) ∈ I.toSubmodule :=
    hom_in J v mark (D.exp_mem hN.closedUnder) hy g
  have he := second_reference D C J v phys I M₀ mark
  let L₀ := onList Q C h hN hc hr inner hs image
  let R := potential Q I V p kill L₀
  let B := fun j => coefficients V p (M₀.ref (X j)) (rep (θ (X j)))
  let dir := fun j => Powers.direction Q C h hN hc hr inner hs image mom (hx j) (hy j)
    (phys j) (mark j)
  have eq (j : ι) : Equations R a (i (v j)) (B j) :=
    equations Q I V p kill L₀ (dir j)
  have agree (j : ι) : (B j).i = V.p (avg θ (X j)) := M₀.agree _ _
  refine ⟨⟨⟨R,B,eq,agree,?_,?_⟩,?_,?_,tau V p,?_⟩⟩
  · intro l
    funext g
    apply Lp.ext
    have hh := V.kill _ (third_le _ (he g))
    rw [map_sub,sub_eq_zero] at hh
    exact (R.row_ae l g).trans (physical_value (D := D) h I V hn l (r g)
      (inner g) (d.exp.symm (s g)) (hh.symm.trans (M₀.agree V _))).symm
  · intro j l
    have hh : (eq j).speed l = eta V.p θ (X j) l := by
      apply Lp.ext
      refine ((eq j).speed_ae l).trans ?_
      change (fun ω => l (V.p (rep (θ (X j)) ω - M₀.ref (X j)))) =ᵐ[μ]
        ⇑(fluct (θ (X j)) (l.comp V.p))
      have h₀ : V.p (M₀.ref (X j)) = V.p (mean μ (θ (X j))) := agree j
      simpa only [LinearMap.comp_apply,map_sub V.p,h₀] using!
        (fluct_real (θ (X j)) (l.comp V.p)).symm
    change (eq j).speed l ∈ (Space.fixed (action S r) ⊤).Wᗮ
    rw [hh]
    apply (Submodule.mem_orthogonal _ _).mpr
    intro y hy'
    apply line_centred D C h I V hn _ (hx j) l y
    intro t
    rw [← phys]
    exact hy' _ (Subgroup.mem_top _)
  · constructor
    · intro g y
      change V.p (d.exp.symm (s (g*y))) = V.p (d.exp.symm (s g)) + V.p (d.exp.symm (s y))
      rw [map_mul s]
      have layer := pairing_layers D I V p kill 0
      simpa only [ExpChart.product,d.exp.apply_symm_apply] using
        layer.first D (image g) (image y)
    intro j t
    change V.p (d.exp.symm (s _)) = _
    rw [mark,d.exp.symm_apply_apply,map_smul,M₀.agree V]
  · intro x g q
    rw [size,lp_ae _ ((R.second x).ae g)]
    apply lp_ae
    filter_upwards [L₀.mem g] with ω hw
    exact (compare_second D I V p kill _ (M₀.inner (inner g)) _ hw _ (image g) (he g) x).symm
  intro j
  exact split_terms V p kill (hy j) (dir j).hZ

end QINilpotent.PaperI.Loops
