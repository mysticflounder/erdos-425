import Erdos425.Area

set_option linter.style.longLine false

/-! # Erdős 425: rational bounds for the twelve band coefficients (proof.md, Section 6)

The decimals in this file are certificates. Each one is checked by exact rational arithmetic. -/

open MeasureTheory Set

namespace Erdos425.Aux

theorem coeff_two (W : Set ℝ) : coeff W 2 =
    √2 * (volume.real (hyp 1 W) + volume.real (hyp 2 W)) / √(2 * volume.real W) := by
  simp [coeff, Finset.sum_Icc_succ_top]

theorem coeff_three (W : Set ℝ) : coeff W 3 =
    √2 * (volume.real (hyp 1 W) + volume.real (hyp 2 W) + volume.real (hyp 3 W)) /
      √(3 * volume.real W) := by
  simp [coeff, Finset.sum_Icc_succ_top]

theorem band_0 : (0.0000536404989419431 : ℝ) ≤ coeff (Ioc (0.00000000020238 : ℝ) 0.00000000063589 ∪ Ioc (359149000 : ℝ) 2096944000) 2 ∧
    coeff (Ioc (0.00000000020238 : ℝ) 0.00000000063589 ∪ Ioc (359149000 : ℝ) 2096944000) 2 ≤ 0.0000536404989419432 := by
  have L : (0.287751360171331446945 : ℝ) ≤ Real.log 1.33342572016 ∧ Real.log 1.33342572016 ≤ 0.287751360171331446948 := by
    refine log_bounds (z := 2083910751 / 14583910751) 13 (by norm_num) (by norm_num) (by norm_num) ?_ ?_ <;>
    norm_num [Finset.sum_range_succ]
  have l2 := log_two_bounds
  have N1 : Real.log (1 * 0.00000000063589 * 2096944000) = Real.log 1.33342572016 := by
    rw [show (1 * 0.00000000063589 * 2096944000 : ℝ) = 1.33342572016 by norm_num]
  have A1 := area_two (k := 1) (a := 0.00000000020238) (b := 0.00000000063589) (c := 359149000) (d := 2096944000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [area_box (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    area_hyp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), N1] at A1
  have N2 : Real.log (2 * 0.00000000063589 * 2096944000) = Real.log 1.33342572016 + Real.log 2 := by
    rw [show (2 * 0.00000000063589 * 2096944000 : ℝ) = 1.33342572016 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have A2 := area_two (k := 2) (a := 0.00000000020238) (b := 0.00000000063589) (c := 359149000) (d := 2096944000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [area_box (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    area_hyp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), N2] at A2
  rw [coeff_two, volume_two (by norm_num) (by norm_num) (by norm_num)]
  refine coeff_bounds (lo := 2.2361044222339396503) (hi := 2.2361044222339396510) (by norm_num) ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [A1, A2]; norm_num; linarith [L.1, L.2, l2.1, l2.2]
  · rw [A1, A2]; norm_num; linarith [L.1, L.2, l2.1, l2.2]

theorem band_1 : (0.0001658062999078882 : ℝ) ≤ coeff (Ioc (0.00000000063589 : ℝ) 0.0000000036464 ∪ Ioc (69456600 : ℝ) 359149000) 3 ∧
    coeff (Ioc (0.00000000063589 : ℝ) 0.0000000036464 ∪ Ioc (69456600 : ℝ) 359149000) 3 ≤ 0.0001658062999078883 := by
  have L : (0.269722444692137918655 : ℝ) ≤ Real.log 1.3096009136 ∧ Real.log 1.3096009136 ≤ 0.269722444692137918658 := by
    refine log_bounds (z := 193500571 / 1443500571) 13 (by norm_num) (by norm_num) (by norm_num) ?_ ?_ <;>
    norm_num [Finset.sum_range_succ]
  have l2 := log_two_bounds
  have l3 := log_three_bounds
  have N1 : Real.log (1 * 0.0000000036464 * 359149000) = Real.log 1.3096009136 := by
    rw [show (1 * 0.0000000036464 * 359149000 : ℝ) = 1.3096009136 by norm_num]
  have A1 := area_two (k := 1) (a := 0.00000000063589) (b := 0.0000000036464) (c := 69456600) (d := 359149000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [area_box (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    area_hyp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), N1] at A1
  have N2 : Real.log (2 * 0.0000000036464 * 359149000) = Real.log 1.3096009136 + Real.log 2 := by
    rw [show (2 * 0.0000000036464 * 359149000 : ℝ) = 1.3096009136 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have A2 := area_two (k := 2) (a := 0.00000000063589) (b := 0.0000000036464) (c := 69456600) (d := 359149000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [area_box (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    area_hyp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), N2] at A2
  have N3 : Real.log (3 * 0.0000000036464 * 359149000) = Real.log 1.3096009136 + Real.log 3 := by
    rw [show (3 * 0.0000000036464 * 359149000 : ℝ) = 1.3096009136 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have A3 := area_two (k := 3) (a := 0.00000000063589) (b := 0.0000000036464) (c := 69456600) (d := 359149000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [area_box (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    area_hyp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), N3] at A3
  rw [coeff_three, volume_two (by norm_num) (by norm_num) (by norm_num)]
  refine coeff_bounds (lo := 3.4563300580205241656) (hi := 3.4563300580205241663) (by norm_num) ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [A1, A2, A3]; norm_num; linarith [L.1, L.2, l2.1, l2.2, l3.1, l3.2]
  · rw [A1, A2, A3]; norm_num; linarith [L.1, L.2, l2.1, l2.2, l3.1, l3.2]

theorem band_2 : (0.0002644567925401055 : ℝ) ≤ coeff (Ioc (0.0000000036464 : ℝ) 0.000000012642 ∪ Ioc (12284190 : ℝ) 69456600) 3 ∧
    coeff (Ioc (0.0000000036464 : ℝ) 0.000000012642 ∪ Ioc (12284190 : ℝ) 69456600) 3 ≤ 0.0002644567925401056 := by
  have L : (0.563118602710384004375 : ℝ) ≤ Real.log 1.7561406744 ∧ Real.log 1.7561406744 ≤ 0.563118602710384004378 := by
    refine log_bounds (z := 945175843 / 3445175843) 20 (by norm_num) (by norm_num) (by norm_num) ?_ ?_ <;>
    norm_num [Finset.sum_range_succ]
  have l2 := log_two_bounds
  have l3 := log_three_bounds
  have A1 := area_two (k := 1) (a := 0.0000000036464) (b := 0.000000012642) (c := 12284190) (d := 69456600)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [area_box (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    area_box (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)] at A1
  have N2 : Real.log (2 * 0.000000012642 * 69456600) = Real.log 1.7561406744 := by
    rw [show (2 * 0.000000012642 * 69456600 : ℝ) = 1.7561406744 by norm_num]
  have A2 := area_two (k := 2) (a := 0.0000000036464) (b := 0.000000012642) (c := 12284190) (d := 69456600)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [area_box (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    area_hyp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), N2] at A2
  have N3 : Real.log (3 * 0.000000012642 * 69456600) = Real.log 1.7561406744 + Real.log 3 - Real.log 2 := by
    rw [show (3 * 0.000000012642 * 69456600 : ℝ) = 1.7561406744 * 3 / 2 by norm_num, Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  have A3 := area_two (k := 3) (a := 0.0000000036464) (b := 0.000000012642) (c := 12284190) (d := 69456600)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [area_box (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    area_hyp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), N3] at A3
  rw [coeff_three, volume_two (by norm_num) (by norm_num) (by norm_num)]
  refine coeff_bounds (lo := 2.4490271828320831710) (hi := 2.4490271828320831717) (by norm_num) ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [A1, A2, A3]; norm_num; linarith [L.1, L.2, l2.1, l2.2, l3.1, l3.2]
  · rw [A1, A2, A3]; norm_num; linarith [L.1, L.2, l2.1, l2.2, l3.1, l3.2]

theorem band_3 : (0.0011426589235102169 : ℝ) ≤ coeff (Ioc (0.000000012642 : ℝ) 0.000000118206 ∪ Ioc (1457760 : ℝ) 12284190) 3 ∧
    coeff (Ioc (0.000000012642 : ℝ) 0.000000118206 ∪ Ioc (1457760 : ℝ) 12284190) 3 ≤ 0.0011426589235102170 := by
  have L : (0.372986655856325515821 : ℝ) ≤ Real.log 1.45206496314 ∧ Real.log 1.45206496314 ≤ 0.372986655856325515824 := by
    refine log_bounds (z := 22603248157 / 122603248157) 15 (by norm_num) (by norm_num) (by norm_num) ?_ ?_ <;>
    norm_num [Finset.sum_range_succ]
  have l2 := log_two_bounds
  have l3 := log_three_bounds
  have N1 : Real.log (1 * 0.000000118206 * 12284190) = Real.log 1.45206496314 := by
    rw [show (1 * 0.000000118206 * 12284190 : ℝ) = 1.45206496314 by norm_num]
  have A1 := area_two (k := 1) (a := 0.000000012642) (b := 0.000000118206) (c := 1457760) (d := 12284190)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [area_box (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    area_hyp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), N1] at A1
  have N2 : Real.log (2 * 0.000000118206 * 12284190) = Real.log 1.45206496314 + Real.log 2 := by
    rw [show (2 * 0.000000118206 * 12284190 : ℝ) = 1.45206496314 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have A2 := area_two (k := 2) (a := 0.000000012642) (b := 0.000000118206) (c := 1457760) (d := 12284190)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [area_box (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    area_hyp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), N2] at A2
  have N3 : Real.log (3 * 0.000000118206 * 12284190) = Real.log 1.45206496314 + Real.log 3 := by
    rw [show (3 * 0.000000118206 * 12284190 : ℝ) = 1.45206496314 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have A3 := area_two (k := 3) (a := 0.000000012642) (b := 0.000000118206) (c := 1457760) (d := 12284190)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [area_box (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    area_hyp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), N3] at A3
  rw [coeff_three, volume_two (by norm_num) (by norm_num) (by norm_num)]
  refine coeff_bounds (lo := 4.6047375380919120926) (hi := 4.6047375380919120933) (by norm_num) ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [A1, A2, A3]; norm_num; linarith [L.1, L.2, l2.1, l2.2, l3.1, l3.2]
  · rw [A1, A2, A3]; norm_num; linarith [L.1, L.2, l2.1, l2.2, l3.1, l3.2]

theorem band_4 : (0.0030782924228306184 : ℝ) ≤ coeff (Ioc (0.000000118206 : ℝ) 0.000000938638 ∪ Ioc (198580 : ℝ) 1457760) 3 ∧
    coeff (Ioc (0.000000118206 : ℝ) 0.000000938638 ∪ Ioc (198580 : ℝ) 1457760) 3 ≤ 0.0030782924228306185 := by
  have L : (0.313575620372021925648 : ℝ) ≤ Real.log 1.36830893088 ∧ Real.log 1.36830893088 ≤ 0.313575620372021925651 := by
    refine log_bounds (z := 1150965409 / 7400965409) 14 (by norm_num) (by norm_num) (by norm_num) ?_ ?_ <;>
    norm_num [Finset.sum_range_succ]
  have l2 := log_two_bounds
  have l3 := log_three_bounds
  have N1 : Real.log (1 * 0.000000938638 * 1457760) = Real.log 1.36830893088 := by
    rw [show (1 * 0.000000938638 * 1457760 : ℝ) = 1.36830893088 by norm_num]
  have A1 := area_two (k := 1) (a := 0.000000118206) (b := 0.000000938638) (c := 198580) (d := 1457760)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [area_box (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    area_hyp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), N1] at A1
  have N2 : Real.log (2 * 0.000000938638 * 1457760) = Real.log 1.36830893088 + Real.log 2 := by
    rw [show (2 * 0.000000938638 * 1457760 : ℝ) = 1.36830893088 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have A2 := area_two (k := 2) (a := 0.000000118206) (b := 0.000000938638) (c := 198580) (d := 1457760)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [area_box (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    area_hyp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), N2] at A2
  have N3 : Real.log (3 * 0.000000938638 * 1457760) = Real.log 1.36830893088 + Real.log 3 := by
    rw [show (3 * 0.000000938638 * 1457760 : ℝ) = 1.36830893088 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have A3 := area_two (k := 3) (a := 0.000000118206) (b := 0.000000938638) (c := 198580) (d := 1457760)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [area_box (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    area_hyp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), N3] at A3
  rw [coeff_three, volume_two (by norm_num) (by norm_num) (by norm_num)]
  refine coeff_bounds (lo := 4.2305751236514514900) (hi := 4.2305751236514514907) (by norm_num) ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [A1, A2, A3]; norm_num; linarith [L.1, L.2, l2.1, l2.2, l3.1, l3.2]
  · rw [A1, A2, A3]; norm_num; linarith [L.1, L.2, l2.1, l2.2, l3.1, l3.2]

theorem band_5 : (0.0078840499688100952 : ℝ) ≤ coeff (Ioc (0.000000938638 : ℝ) 0.00000657326 ∪ Ioc (28731.6 : ℝ) 198580) 3 ∧
    coeff (Ioc (0.000000938638 : ℝ) 0.00000657326 ∪ Ioc (28731.6 : ℝ) 198580) 3 ≤ 0.0078840499688100953 := by
  have L : (0.266446666880847372304 : ℝ) ≤ Real.log 1.3053179708 ∧ Real.log 1.3053179708 ≤ 0.266446666880847372307 := by
    refine log_bounds (z := 763294927 / 5763294927) 13 (by norm_num) (by norm_num) (by norm_num) ?_ ?_ <;>
    norm_num [Finset.sum_range_succ]
  have l2 := log_two_bounds
  have l3 := log_three_bounds
  have N1 : Real.log (1 * 0.00000657326 * 198580) = Real.log 1.3053179708 := by
    rw [show (1 * 0.00000657326 * 198580 : ℝ) = 1.3053179708 by norm_num]
  have A1 := area_two (k := 1) (a := 0.000000938638) (b := 0.00000657326) (c := 28731.6) (d := 198580)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [area_box (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    area_hyp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), N1] at A1
  have N2 : Real.log (2 * 0.00000657326 * 198580) = Real.log 1.3053179708 + Real.log 2 := by
    rw [show (2 * 0.00000657326 * 198580 : ℝ) = 1.3053179708 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have A2 := area_two (k := 2) (a := 0.000000938638) (b := 0.00000657326) (c := 28731.6) (d := 198580)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [area_box (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    area_hyp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), N2] at A2
  have N3 : Real.log (3 * 0.00000657326 * 198580) = Real.log 1.3053179708 + Real.log 3 := by
    rw [show (3 * 0.00000657326 * 198580 : ℝ) = 1.3053179708 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have A3 := area_two (k := 3) (a := 0.000000938638) (b := 0.00000657326) (c := 28731.6) (d := 198580)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [area_box (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    area_hyp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), N3] at A3
  rw [coeff_three, volume_two (by norm_num) (by norm_num) (by norm_num)]
  refine coeff_bounds (lo := 3.9794745146925056970) (hi := 3.9794745146925056977) (by norm_num) ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [A1, A2, A3]; norm_num; linarith [L.1, L.2, l2.1, l2.2, l3.1, l3.2]
  · rw [A1, A2, A3]; norm_num; linarith [L.1, L.2, l2.1, l2.2, l3.1, l3.2]

theorem band_6 : (0.0203290366734490656 : ℝ) ≤ coeff (Ioc (0.00000657326 : ℝ) 0.0000445544 ∪ Ioc (4252.46 : ℝ) 28731.6) 3 ∧
    coeff (Ioc (0.00000657326 : ℝ) 0.0000445544 ∪ Ioc (4252.46 : ℝ) 28731.6) 3 ≤ 0.0203290366734490657 := by
  have L : (0.246953197845732005126 : ℝ) ≤ Real.log 1.28011919904 ∧ Real.log 1.28011919904 ≤ 0.246953197845732005129 := by
    refine log_bounds (z := 875372497 / 7125372497) 12 (by norm_num) (by norm_num) (by norm_num) ?_ ?_ <;>
    norm_num [Finset.sum_range_succ]
  have l2 := log_two_bounds
  have l3 := log_three_bounds
  have N1 : Real.log (1 * 0.0000445544 * 28731.6) = Real.log 1.28011919904 := by
    rw [show (1 * 0.0000445544 * 28731.6 : ℝ) = 1.28011919904 by norm_num]
  have A1 := area_two (k := 1) (a := 0.00000657326) (b := 0.0000445544) (c := 4252.46) (d := 28731.6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [area_box (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    area_hyp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), N1] at A1
  have N2 : Real.log (2 * 0.0000445544 * 28731.6) = Real.log 1.28011919904 + Real.log 2 := by
    rw [show (2 * 0.0000445544 * 28731.6 : ℝ) = 1.28011919904 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have A2 := area_two (k := 2) (a := 0.00000657326) (b := 0.0000445544) (c := 4252.46) (d := 28731.6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [area_box (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    area_hyp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), N2] at A2
  have N3 : Real.log (3 * 0.0000445544 * 28731.6) = Real.log 1.28011919904 + Real.log 3 := by
    rw [show (3 * 0.0000445544 * 28731.6 : ℝ) = 1.28011919904 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have A3 := area_two (k := 3) (a := 0.00000657326) (b := 0.0000445544) (c := 4252.46) (d := 28731.6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [area_box (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    area_hyp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), N3] at A3
  rw [coeff_three, volume_two (by norm_num) (by norm_num) (by norm_num)]
  refine coeff_bounds (lo := 3.8954757690450034426) (hi := 3.8954757690450034433) (by norm_num) ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [A1, A2, A3]; norm_num; linarith [L.1, L.2, l2.1, l2.2, l3.1, l3.2]
  · rw [A1, A2, A3]; norm_num; linarith [L.1, L.2, l2.1, l2.2, l3.1, l3.2]

theorem band_7 : (0.0528848691056217075 : ℝ) ≤ coeff (Ioc (0.0000445544 : ℝ) 0.000301986 ∪ Ioc (631.114 : ℝ) 4252.46) 3 ∧
    coeff (Ioc (0.0000445544 : ℝ) 0.000301986 ∪ Ioc (631.114 : ℝ) 4252.46) 3 ≤ 0.0528848691056217076 := by
  have L : (0.250123018714303508854 : ℝ) ≤ Real.log 1.28418338556 ∧ Real.log 1.28418338556 ≤ 0.250123018714303508857 := by
    refine log_bounds (z := 7104584639 / 57104584639) 12 (by norm_num) (by norm_num) (by norm_num) ?_ ?_ <;>
    norm_num [Finset.sum_range_succ]
  have l2 := log_two_bounds
  have l3 := log_three_bounds
  have N1 : Real.log (1 * 0.000301986 * 4252.46) = Real.log 1.28418338556 := by
    rw [show (1 * 0.000301986 * 4252.46 : ℝ) = 1.28418338556 by norm_num]
  have A1 := area_two (k := 1) (a := 0.0000445544) (b := 0.000301986) (c := 631.114) (d := 4252.46)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [area_box (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    area_hyp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), N1] at A1
  have N2 : Real.log (2 * 0.000301986 * 4252.46) = Real.log 1.28418338556 + Real.log 2 := by
    rw [show (2 * 0.000301986 * 4252.46 : ℝ) = 1.28418338556 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have A2 := area_two (k := 2) (a := 0.0000445544) (b := 0.000301986) (c := 631.114) (d := 4252.46)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [area_box (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    area_hyp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), N2] at A2
  have N3 : Real.log (3 * 0.000301986 * 4252.46) = Real.log 1.28418338556 + Real.log 3 := by
    rw [show (3 * 0.000301986 * 4252.46 : ℝ) = 1.28418338556 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have A3 := area_two (k := 3) (a := 0.0000445544) (b := 0.000301986) (c := 631.114) (d := 4252.46)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [area_box (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    area_hyp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), N3] at A3
  rw [coeff_three, volume_two (by norm_num) (by norm_num) (by norm_num)]
  refine coeff_bounds (lo := 3.8977330300124840048) (hi := 3.8977330300124840055) (by norm_num) ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [A1, A2, A3]; norm_num; linarith [L.1, L.2, l2.1, l2.2, l3.1, l3.2]
  · rw [A1, A2, A3]; norm_num; linarith [L.1, L.2, l2.1, l2.2, l3.1, l3.2]

theorem band_8 : (0.1366090224021490507 : ℝ) ≤ coeff (Ioc (0.000301986 : ℝ) 0.00202691 ∪ Ioc (94.1748 : ℝ) 631.114) 3 ∧
    coeff (Ioc (0.000301986 : ℝ) 0.00202691 ∪ Ioc (94.1748 : ℝ) 631.114) 3 ≤ 0.1366090224021490508 := by
  have L : (0.246243698743272398016 : ℝ) ≤ Real.log 1.27921127774 ∧ Real.log 1.27921127774 ≤ 0.246243698743272398019 := by
    refine log_bounds (z := 13960563887 / 113960563887) 12 (by norm_num) (by norm_num) (by norm_num) ?_ ?_ <;>
    norm_num [Finset.sum_range_succ]
  have l2 := log_two_bounds
  have l3 := log_three_bounds
  have N1 : Real.log (1 * 0.00202691 * 631.114) = Real.log 1.27921127774 := by
    rw [show (1 * 0.00202691 * 631.114 : ℝ) = 1.27921127774 by norm_num]
  have A1 := area_two (k := 1) (a := 0.000301986) (b := 0.00202691) (c := 94.1748) (d := 631.114)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [area_box (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    area_hyp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), N1] at A1
  have N2 : Real.log (2 * 0.00202691 * 631.114) = Real.log 1.27921127774 + Real.log 2 := by
    rw [show (2 * 0.00202691 * 631.114 : ℝ) = 1.27921127774 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have A2 := area_two (k := 2) (a := 0.000301986) (b := 0.00202691) (c := 94.1748) (d := 631.114)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [area_box (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    area_hyp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), N2] at A2
  have N3 : Real.log (3 * 0.00202691 * 631.114) = Real.log 1.27921127774 + Real.log 3 := by
    rw [show (3 * 0.00202691 * 631.114 : ℝ) = 1.27921127774 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have A3 := area_two (k := 3) (a := 0.000301986) (b := 0.00202691) (c := 94.1748) (d := 631.114)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [area_box (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    area_hyp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), N3] at A3
  rw [coeff_three, volume_two (by norm_num) (by norm_num) (by norm_num)]
  refine coeff_bounds (lo := 3.8769327371039012241) (hi := 3.8769327371039012248) (by norm_num) ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [A1, A2, A3]; norm_num; linarith [L.1, L.2, l2.1, l2.2, l3.1, l3.2]
  · rw [A1, A2, A3]; norm_num; linarith [L.1, L.2, l2.1, l2.2, l3.1, l3.2]

theorem band_9 : (0.3530474760158536632 : ℝ) ≤ coeff (Ioc (0.00202691 : ℝ) 0.0135674 ∪ Ioc (14.1010 : ℝ) 94.1748) 3 ∧
    coeff (Ioc (0.00202691 : ℝ) 0.0135674 ∪ Ioc (14.1010 : ℝ) 94.1748) 3 ≤ 0.3530474760158536634 := by
  have L : (0.245067207261471840696 : ℝ) ≤ Real.log 1.27770718152 ∧ Real.log 1.27770718152 ≤ 0.245067207261471840699 := by
    refine log_bounds (z := 3471339769 / 28471339769) 12 (by norm_num) (by norm_num) (by norm_num) ?_ ?_ <;>
    norm_num [Finset.sum_range_succ]
  have l2 := log_two_bounds
  have l3 := log_three_bounds
  have N1 : Real.log (1 * 0.0135674 * 94.1748) = Real.log 1.27770718152 := by
    rw [show (1 * 0.0135674 * 94.1748 : ℝ) = 1.27770718152 by norm_num]
  have A1 := area_two (k := 1) (a := 0.00202691) (b := 0.0135674) (c := 14.1010) (d := 94.1748)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [area_box (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    area_hyp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), N1] at A1
  have N2 : Real.log (2 * 0.0135674 * 94.1748) = Real.log 1.27770718152 + Real.log 2 := by
    rw [show (2 * 0.0135674 * 94.1748 : ℝ) = 1.27770718152 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have A2 := area_two (k := 2) (a := 0.00202691) (b := 0.0135674) (c := 14.1010) (d := 94.1748)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [area_box (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    area_hyp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), N2] at A2
  have N3 : Real.log (3 * 0.0135674 * 94.1748) = Real.log 1.27770718152 + Real.log 3 := by
    rw [show (3 * 0.0135674 * 94.1748 : ℝ) = 1.27770718152 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have A3 := area_two (k := 3) (a := 0.00202691) (b := 0.0135674) (c := 14.1010) (d := 94.1748)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [area_box (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    area_hyp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), N3] at A3
  rw [coeff_three, volume_two (by norm_num) (by norm_num) (by norm_num)]
  refine coeff_bounds (lo := 3.8695035882110688192) (hi := 3.8695035882110688199) (by norm_num) ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [A1, A2, A3]; norm_num; linarith [L.1, L.2, l2.1, l2.2, l3.1, l3.2]
  · rw [A1, A2, A3]; norm_num; linarith [L.1, L.2, l2.1, l2.2, l3.1, l3.2]

theorem band_10 : (0.9119698584057955993 : ℝ) ≤ coeff (Ioc (0.0135674 : ℝ) 0.0910822 ∪ Ioc (2.17060 : ℝ) 14.1010) 3 ∧
    coeff (Ioc (0.0135674 : ℝ) 0.0910822 ∪ Ioc (2.17060 : ℝ) 14.1010) 3 ≤ 0.9119698584057955995 := by
  have L : (0.250252833366149466272 : ℝ) ≤ Real.log 1.2843501022 ∧ Real.log 1.2843501022 ≤ 0.250252833366149466275 := by
    refine log_bounds (z := 1421750511 / 11421750511) 12 (by norm_num) (by norm_num) (by norm_num) ?_ ?_ <;>
    norm_num [Finset.sum_range_succ]
  have l2 := log_two_bounds
  have l3 := log_three_bounds
  have N1 : Real.log (1 * 0.0910822 * 14.1010) = Real.log 1.2843501022 := by
    rw [show (1 * 0.0910822 * 14.1010 : ℝ) = 1.2843501022 by norm_num]
  have A1 := area_two (k := 1) (a := 0.0135674) (b := 0.0910822) (c := 2.17060) (d := 14.1010)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [area_box (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    area_hyp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), N1] at A1
  have N2 : Real.log (2 * 0.0910822 * 14.1010) = Real.log 1.2843501022 + Real.log 2 := by
    rw [show (2 * 0.0910822 * 14.1010 : ℝ) = 1.2843501022 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have A2 := area_two (k := 2) (a := 0.0135674) (b := 0.0910822) (c := 2.17060) (d := 14.1010)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [area_box (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    area_hyp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), N2] at A2
  have N3 : Real.log (3 * 0.0910822 * 14.1010) = Real.log 1.2843501022 + Real.log 3 := by
    rw [show (3 * 0.0910822 * 14.1010 : ℝ) = 1.2843501022 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have A3 := area_two (k := 3) (a := 0.0135674) (b := 0.0910822) (c := 2.17060) (d := 14.1010)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [area_box (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    area_hyp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), N3] at A3
  rw [coeff_three, volume_two (by norm_num) (by norm_num) (by norm_num)]
  refine coeff_bounds (lo := 3.8704362009916864797) (hi := 3.8704362009916864804) (by norm_num) ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [A1, A2, A3]; norm_num; linarith [L.1, L.2, l2.1, l2.2, l3.1, l3.2]
  · rw [A1, A2, A3]; norm_num; linarith [L.1, L.2, l2.1, l2.2, l3.1, l3.2]

theorem band_11 : (2.3930396214471274417 : ℝ) ≤ coeff (Ioc (0.0910822 : ℝ) 1.18211 ∪ Ioc (1.18211 : ℝ) 2.17060) 3 ∧
    coeff (Ioc (0.0910822 : ℝ) 1.18211 ∪ Ioc (1.18211 : ℝ) 2.17060) 3 ≤ 2.3930396214471274422 := by
  have L : (0.249157423729435978230 : ℝ) ≤ Real.log 1.282943983 ∧ Real.log 1.282943983 ≤ 0.249157423729435978233 := by
    refine log_bounds (z := 282943983 / 2282943983) 12 (by norm_num) (by norm_num) (by norm_num) ?_ ?_ <;>
    norm_num [Finset.sum_range_succ]
  have L' : (0.334601954519207527893 : ℝ) ≤ Real.log 1.3973840521 ∧ Real.log 1.3973840521 ≤ 0.334601954519207527896 := by
    refine log_bounds (z := 3973840521 / 23973840521) 14 (by norm_num) (by norm_num) (by norm_num) ?_ ?_ <;>
    norm_num [Finset.sum_range_succ]
  have l2 := log_two_bounds
  have l3 := log_three_bounds
  have M1 : Real.log (1 * 1.18211 * 1.18211) = Real.log 1.3973840521 := by
    rw [show (1 * 1.18211 * 1.18211 : ℝ) = 1.3973840521 by norm_num]
  have N : Real.log (2.17060 / 1.18211) = Real.log 1.282943983 + Real.log 2 - Real.log 1.3973840521 := by
    rw [show (2.17060 / 1.18211 : ℝ) = 1.282943983 * 2 / 1.3973840521 by norm_num, Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  have A1 := area_two (k := 1) (a := 0.0910822) (b := 1.18211) (c := 1.18211) (d := 2.17060)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [area_hyp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    area_hyp' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), M1, N] at A1
  have M2 : Real.log (2 * 1.18211 * 1.18211) = Real.log 1.3973840521 + Real.log 2 := by
    rw [show (2 * 1.18211 * 1.18211 : ℝ) = 1.3973840521 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have A2 := area_two (k := 2) (a := 0.0910822) (b := 1.18211) (c := 1.18211) (d := 2.17060)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [area_hyp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    area_hyp' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), M2, N] at A2
  have M3 : Real.log (3 * 1.18211 * 1.18211) = Real.log 1.3973840521 + Real.log 3 := by
    rw [show (3 * 1.18211 * 1.18211 : ℝ) = 1.3973840521 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have A3 := area_two (k := 3) (a := 0.0910822) (b := 1.18211) (c := 1.18211) (d := 2.17060)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [area_hyp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    area_hyp' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), M3, N] at A3
  rw [coeff_three, volume_two (by norm_num) (by norm_num) (by norm_num)]
  refine coeff_bounds (lo := 4.2264607471623801384) (hi := 4.2264607471623801391) (by norm_num) ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [A1, A2, A3]; norm_num; linarith [L.1, L.2, l2.1, l2.2, l3.1, l3.2, L'.1, L'.2]
  · rw [A1, A2, A3]; norm_num; linarith [L.1, L.2, l2.1, l2.2, l3.1, l3.2, L'.1, L'.2]

end Erdos425.Aux
