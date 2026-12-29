module

public import QINilpotent.PaperI.KernelPassive.Shared
public import QINilpotent.PaperI.LoopList.Free

/-! A single comparison on the chosen list works for every scalar
measurement. The resulting second and third readings are represented by
actual linear maps before testing. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Kernels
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
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z]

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
theorem build :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (Mark.second I) U) (_hn : Attains I θ)
      (M₀ : SecondMark e I (avg θ)) (p : M →ₗ[ℝ] Z) (_kill : ∀ a ∈ fourth I, p a = 0)
      (_hx : ∀ j, X j ∈ FirstMap.inner (avg θ) I)
      (_mark : ∀ j, ∀ t : ℝ, s (a.exp (t • i (v j))) = d.exp (t • M₀.ref (X j))),
    Nonempty (Shared (action S r) a (fun j => i (v j))
      (fun j => V.p (avg θ (X j))) (tensor V p)
      (fun l g => Scalar.integral e S ((eta V.p θ).flip l) (r g))) := by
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
  let K := fun g ω => comparison d (V.s.comp V.p) (L₀.ref g) (L₀.F.b g ω)
  have van (q : Dual ℝ Z) : ∀ x ∈ fourth I, (q.comp p) x = 0 := by
    intro x h
    rw [LinearMap.comp_apply,kill x h,map_zero]
  let R := fun (q : Dual ℝ Z) => Powers.potential Q I V (q.comp p) (van q) L₀
  let A₀ := fun (q : Dual ℝ Z) j => coefficients V (q.comp p) (M₀.ref (X j)) (rep (θ (X j)))
  let dir := fun j => Powers.direction Q C h hN hc hr inner hs image mom (hx j) (hy j)
    (phys j) (mark j)
  have eq (q : Dual ℝ Z) (j : ι) : Equations (R q) a (i (v j)) (A₀ q j) :=
    equations Q I V (q.comp p) (van q) L₀ (dir j)
  have agree (q : Dual ℝ Z) (j : ι) : (A₀ q j).i = V.p (avg θ (X j)) := M₀.agree _ _
  refine ⟨⟨fun q => ⟨R q,A₀ q,eq q,agree q,?_,?_⟩,?_,?_⟩⟩
  · intro l
    funext g
    apply Lp.ext
    have hh := V.kill _ (third_le _ (he g))
    rw [map_sub,sub_eq_zero] at hh
    exact ((R q).row_ae l g).trans (physical_value (D := D) h I V hn l (r g)
      (inner g) (d.exp.symm (s g)) (hh.symm.trans (M₀.agree V _))).symm
  · intro j l
    have hh : (eq q j).speed l = eta V.p θ (X j) l := by
      apply Lp.ext
      refine ((eq q j).speed_ae l).trans ?_
      change (fun ω => l (V.p (rep (θ (X j)) ω - M₀.ref (X j)))) =ᵐ[μ]
        ⇑(fluct (θ (X j)) (l.comp V.p))
      have h₀ : V.p (M₀.ref (X j)) = V.p (mean μ (θ (X j))) := agree q j
      simpa only [LinearMap.comp_apply,map_sub V.p,h₀] using!
        (fluct_real (θ (X j)) (l.comp V.p)).symm
    change (eq q j).speed l ∈ (Space.fixed (action S r) ⊤).Wᗮ
    rw [hh]
    apply (Submodule.mem_orthogonal _ _).mpr
    intro y hy'
    apply line_centred D C h I V hn _ (hx j) l y
    intro t
    rw [← phys]
    exact hy' _ (Subgroup.mem_top _)
  · intro g ω
    exact ⟨Module.Dual.eval ℝ Z (p (K g ω)),fun _ => rfl⟩
  intro q
  refine ⟨fun g ω => ⟨psi V (q.comp p) (K g ω),fun _ => rfl⟩,?_⟩
  intro x hx' g
  filter_upwards [L₀.mem g] with ω hw
  exact psi_kill V (q.comp p) (van q)
    (comparison_mem D I V _ (L₀.image g) _ hw) hx'

end Kernels

end QINilpotent.PaperI
