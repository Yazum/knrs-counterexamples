import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# L¹ approximation by finite fiber averages

Labels of zero measure are retained. Division by their mass uses the ordinary
real inverse at zero, and their contribution to every integral is zero.
-/

open MeasureTheory Set
open scoped BigOperators Classical

namespace KNRSKernels

variable {α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι]
  [Fintype ι] [MeasurableSingletonClass ι]

/-- Integration can be split over all fibers of a finite measurable label map. -/
theorem integral_eq_sum_fibers (μ : Measure α) {c : α → ι} (hc : Measurable c)
    (f : α → ℝ) (hf : Integrable f μ) :
    (∫ x, f x ∂μ) = ∑ i : ι, ∫ x in c ⁻¹' {i}, f x ∂μ := by
  have hcover : (⋃ i : ι, c ⁻¹' {i}) = Set.univ := by ext x; simp
  have h := integral_iUnion (fun i : ι => hc (measurableSet_singleton i))
    (pairwise_disjoint_fiber c)
    (show IntegrableOn f (⋃ i : ι, c ⁻¹' {i}) μ by simpa only [hcover, integrableOn_univ] using hf)
  simpa only [hcover, Measure.restrict_univ, tsum_fintype] using h

/-- Every real function of finitely many measurable labels is integrable in finite measure. -/
theorem integrable_comp_finite (μ : Measure α) [IsFiniteMeasure μ]
    {c : α → ι} (hc : Measurable c) (a : ι → ℝ) :
    Integrable (fun x => a (c x)) μ := by
  apply (MemLp.of_bound (p := 1) ((measurable_of_finite a).comp hc).aestronglyMeasurable
    (∑ i : ι, ‖a i‖) ?_).integrable le_rfl
  exact Filter.Eventually.of_forall fun x =>
    Finset.single_le_sum (fun i _ => norm_nonneg (a i)) (Finset.mem_univ (c x))

/-- The average over the fiber containing a point, with value zero on null fibers. -/
noncomputable def fiberAverage (μ : Measure α) (c : α → ι) (f : α → ℝ) (x : α) : ℝ :=
  (∫ y in c ⁻¹' {c x}, f y ∂μ) / μ.real (c ⁻¹' {c x})

theorem integrable_fiberAverage (μ : Measure α) [IsFiniteMeasure μ]
    {c : α → ι} (hc : Measurable c) (f : α → ℝ) :
    Integrable (fiberAverage μ c f) μ :=
  integrable_comp_finite μ hc (fun i => (∫ y in c ⁻¹' {i}, f y ∂μ) / μ.real (c ⁻¹' {i}))

omit [Fintype ι] in
/-- On a single cell, averaging contracts the distance to any fixed constant. -/
theorem fiberAverage_cell_abs_sub_le (μ : Measure α) [IsFiniteMeasure μ]
    {c : α → ι} (hc : Measurable c) (f : α → ℝ) (hf : Integrable f μ)
    (a : ι → ℝ) (i : ι) :
    (∫ x in c ⁻¹' {i}, |fiberAverage μ c f x - a (c x)| ∂μ) ≤
      ∫ x in c ⁻¹' {i}, |f x - a (c x)| ∂μ := by
  have hs := hc (measurableSet_singleton i)
  have hleft : (∫ x in c ⁻¹' {i}, |fiberAverage μ c f x - a (c x)| ∂μ) =
      μ.real (c ⁻¹' {i}) * |(∫ x in c ⁻¹' {i}, f x ∂μ) / μ.real (c ⁻¹' {i}) - a i| := by
    rw [← smul_eq_mul, ← setIntegral_const]
    apply setIntegral_congr_fun hs
    intro x hx
    have hx' : c x = i := hx
    simp only [fiberAverage, hx']
  have hright : (∫ x in c ⁻¹' {i}, |f x - a (c x)| ∂μ) =
      ∫ x in c ⁻¹' {i}, |f x - a i| ∂μ := by
    apply setIntegral_congr_fun hs
    intro x hx
    have hx' : c x = i := hx
    simp only [hx']
  rw [hleft, hright]
  by_cases hz : μ.real (c ⁻¹' {i}) = 0
  · rw [hz, zero_mul]
    exact integral_nonneg (fun x => abs_nonneg _)
  · have hnonneg : 0 ≤ μ.real (c ⁻¹' {i}) := measureReal_nonneg
    calc
      μ.real (c ⁻¹' {i}) * |(∫ x in c ⁻¹' {i}, f x ∂μ) / μ.real (c ⁻¹' {i}) - a i| =
          |(∫ x in c ⁻¹' {i}, f x ∂μ) - μ.real (c ⁻¹' {i}) * a i| := by
        conv_lhs => lhs; rw [← abs_of_nonneg hnonneg]
        rw [← abs_mul]
        congr 1
        rw [mul_sub, mul_div_cancel₀ _ hz]
      _ = |∫ x in c ⁻¹' {i}, f x - a i ∂μ| := by
        rw [integral_sub hf.integrableOn (integrable_const _), setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in c ⁻¹' {i}, |f x - a i| ∂μ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => f x - a i)

/-- Averaging contracts the L¹ distance to every function of the same labels. -/
theorem integral_abs_fiberAverage_sub_le (μ : Measure α) [IsFiniteMeasure μ]
    {c : α → ι} (hc : Measurable c) (f : α → ℝ) (hf : Integrable f μ) (a : ι → ℝ) :
    (∫ x, |fiberAverage μ c f x - a (c x)| ∂μ) ≤ ∫ x, |f x - a (c x)| ∂μ := by
  rw [integral_eq_sum_fibers μ hc (fun x => |fiberAverage μ c f x - a (c x)|)
    ((integrable_fiberAverage μ hc f).sub (integrable_comp_finite μ hc a)).abs,
    integral_eq_sum_fibers μ hc (fun x => |f x - a (c x)|)
      (hf.sub (integrable_comp_finite μ hc a)).abs]
  exact Finset.sum_le_sum fun i _ => fiberAverage_cell_abs_sub_le μ hc f hf a i

/-- A good finite-grid approximant makes the corresponding averages good as well. -/
theorem integral_abs_sub_fiberAverage_le (μ : Measure α) [IsFiniteMeasure μ]
    {c : α → ι} (hc : Measurable c) (f : α → ℝ) (hf : Integrable f μ) (a : ι → ℝ) :
    (∫ x, |f x - fiberAverage μ c f x| ∂μ) ≤ 2 * ∫ x, |f x - a (c x)| ∂μ := by
  have ha := integrable_comp_finite μ hc a
  have hA := integrable_fiberAverage μ hc f
  calc
    (∫ x, |f x - fiberAverage μ c f x| ∂μ) ≤
        ∫ x, |f x - a (c x)| + |fiberAverage μ c f x - a (c x)| ∂μ := by
      apply integral_mono (hf.sub hA).abs ((hf.sub ha).abs.add (hA.sub ha).abs)
      intro x
      have h := abs_add_le (f x - a (c x)) (a (c x) - fiberAverage μ c f x)
      simpa only [sub_add_sub_cancel, abs_sub_comm (a (c x))] using h
    _ = (∫ x, |f x - a (c x)| ∂μ) + ∫ x, |fiberAverage μ c f x - a (c x)| ∂μ :=
      integral_add (hf.sub ha).abs (hA.sub ha).abs
    _ ≤ 2 * ∫ x, |f x - a (c x)| ∂μ := by
      have h := integral_abs_fiberAverage_sub_le μ hc f hf a
      linarith

#print axioms integral_abs_sub_fiberAverage_le

end KNRSKernels
