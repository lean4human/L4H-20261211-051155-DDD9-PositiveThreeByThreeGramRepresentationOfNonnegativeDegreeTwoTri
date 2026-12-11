import Target

open scoped ComplexOrder Matrix

-- The concrete degree-two trigonometric polynomial.
noncomputable def wp_F (c0 c1 s1 c2 s2 θ : ℝ) : ℝ :=
  c0 + c1 * Real.cos θ + s1 * Real.sin θ + c2 * Real.cos (2 * θ) + s2 * Real.sin (2 * θ)

-- Coefficients of the degree-one cofactor after removing the double zero at α.
noncomputable def wp_A (c1 s1 c2 s2 α : ℝ) : ℝ :=
  -(c1 * Real.cos α + s1 * Real.sin α) / 2 - (c2 * Real.cos (2 * α) + s2 * Real.sin (2 * α))

noncomputable def wp_P (c2 s2 α : ℝ) : ℝ := -(c2 * Real.cos α + s2 * Real.sin α)

noncomputable def wp_R (c2 s2 α : ℝ) : ℝ := c2 * Real.sin α - s2 * Real.cos α

lemma wp_exists_min (c0 c1 s1 c2 s2 : ℝ) :
    ∃ α : ℝ, ∀ θ : ℝ, wp_F c0 c1 s1 c2 s2 α ≤ wp_F c0 c1 s1 c2 s2 θ := by
  have hcont : Continuous (wp_F c0 c1 s1 c2 s2) := by
    have h : wp_F c0 c1 s1 c2 s2 = fun θ => c0 + c1 * Real.cos θ + s1 * Real.sin θ
        + c2 * Real.cos (2 * θ) + s2 * Real.sin (2 * θ) := rfl
    rw [h]
    fun_prop
  have hper : Function.Periodic (wp_F c0 c1 s1 c2 s2) (2 * Real.pi) := by
    intro θ
    have h2 : 2 * (θ + 2 * Real.pi) = 2 * θ + 2 * Real.pi + 2 * Real.pi := by ring
    simp only [wp_F, h2, Real.cos_add_two_pi, Real.sin_add_two_pi]
  obtain ⟨x, ⟨α, rfl⟩, hx⟩ :=
    (hper.compact_of_continuous (by positivity) hcont).exists_isLeast (Set.range_nonempty _)
  exact ⟨α, fun θ => hx ⟨θ, rfl⟩⟩

lemma wp_deriv_zero (c0 c1 s1 c2 s2 α : ℝ)
    (hmin : ∀ θ : ℝ, wp_F c0 c1 s1 c2 s2 α ≤ wp_F c0 c1 s1 c2 s2 θ) :
    -c1 * Real.sin α + s1 * Real.cos α - 2 * c2 * Real.sin (2 * α)
      + 2 * s2 * Real.cos (2 * α) = 0 := by
  have hd := ((((hasDerivAt_const (x := α) (c := c0)).add
      ((Real.hasDerivAt_cos α).const_mul c1)).add
      ((Real.hasDerivAt_sin α).const_mul s1)).add
      ((((hasDerivAt_id' (x := α)).const_mul (2 : ℝ)).cos).const_mul c2)).add
      ((((hasDerivAt_id' (x := α)).const_mul (2 : ℝ)).sin).const_mul s2)
  have hloc : IsLocalMin (wp_F c0 c1 s1 c2 s2) α := Filter.Eventually.of_forall hmin
  have h0 := hloc.hasDerivAt_eq_zero hd
  linear_combination h0

lemma wp_factor (c0 c1 s1 c2 s2 α θ : ℝ)
    (hD : -c1 * Real.sin α + s1 * Real.cos α - 2 * c2 * Real.sin (2 * α)
      + 2 * s2 * Real.cos (2 * α) = 0) :
    wp_F c0 c1 s1 c2 s2 θ - wp_F c0 c1 s1 c2 s2 α =
      (2 - 2 * Real.cos (θ - α)) * (wp_A c1 s1 c2 s2 α + wp_P c2 s2 α * Real.cos θ
        + wp_R c2 s2 α * Real.sin θ) := by
  simp only [wp_F, wp_A, wp_P, wp_R, Real.cos_two_mul, Real.sin_two_mul, Real.cos_sub] at hD ⊢
  linear_combination (Real.cos α * Real.sin θ - Real.cos θ * Real.sin α) * hD
    + (-2 * Real.sin α * (-c2 * Real.sin α + Real.cos α * s2)) * Real.sin_sq_add_cos_sq θ
    + (-c1 * Real.cos θ - 4 * c2 * Real.cos α * Real.cos θ - 2 * c2 * Real.cos θ ^ 2 + 2 * c2
      - 4 * Real.cos α * s2 * Real.sin θ - 2 * Real.cos θ * s2 * Real.sin θ
      - s1 * Real.sin θ) * Real.sin_sq_add_cos_sq α

lemma wp_H_nonneg (F : ℝ → ℝ) (m A P R α : ℝ) (hmin : ∀ θ, m ≤ F θ)
    (hfac : ∀ θ, F θ - m =
      (2 - 2 * Real.cos (θ - α)) * (A + P * Real.cos θ + R * Real.sin θ)) :
    ∀ θ, 0 ≤ A + P * Real.cos θ + R * Real.sin θ := by
  have hlt : ∀ θ, Real.cos (θ - α) < 1 → 0 ≤ A + P * Real.cos θ + R * Real.sin θ := by
    intro θ hθ
    have h1 : 0 < 2 - 2 * Real.cos (θ - α) := by linarith
    have h2 : 0 ≤ (2 - 2 * Real.cos (θ - α)) * (A + P * Real.cos θ + R * Real.sin θ) := by
      rw [← hfac θ]
      linarith [hmin θ]
    exact nonneg_of_mul_nonneg_right h2 h1
  have hα : 0 ≤ A + P * Real.cos α + R * Real.sin α := by
    have hcl : IsClosed {θ : ℝ | 0 ≤ A + P * Real.cos θ + R * Real.sin θ} :=
      isClosed_le continuous_const (by fun_prop)
    have hsub : Set.Ioo α (α + 1) ⊆ {θ : ℝ | 0 ≤ A + P * Real.cos θ + R * Real.sin θ} := by
      intro θ hθ
      apply hlt
      have h0 : Real.cos (θ - α) < Real.cos 0 :=
        Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
          (by linarith [hθ.2, Real.pi_gt_three]) (by linarith [hθ.1])
      rwa [Real.cos_zero] at h0
    have hmem : α ∈ closure (Set.Ioo α (α + 1)) := by
      rw [closure_Ioo (by linarith : α < α + 1).ne]
      exact ⟨le_rfl, by linarith⟩
    exact hcl.closure_subset_iff.mpr hsub hmem
  intro θ
  rcases lt_or_eq_of_le (Real.cos_le_one (θ - α)) with h | h
  · exact hlt θ h
  · rw [Real.cos_sub] at h
    have hsq : (Real.cos θ - Real.cos α) ^ 2 + (Real.sin θ - Real.sin α) ^ 2 = 0 := by
      linear_combination Real.sin_sq_add_cos_sq θ + Real.sin_sq_add_cos_sq α - 2 * h
    have hc2 : (Real.cos θ - Real.cos α) ^ 2 = 0 := by
      linarith [sq_nonneg (Real.cos θ - Real.cos α), sq_nonneg (Real.sin θ - Real.sin α)]
    have hs2 : (Real.sin θ - Real.sin α) ^ 2 = 0 := by
      linarith [sq_nonneg (Real.cos θ - Real.cos α), sq_nonneg (Real.sin θ - Real.sin α)]
    have hc : Real.cos θ = Real.cos α := by
      have := (pow_eq_zero_iff (n := 2) (by norm_num)).mp hc2
      linarith
    have hs : Real.sin θ = Real.sin α := by
      have := (pow_eq_zero_iff (n := 2) (by norm_num)).mp hs2
      linarith
    rw [hc, hs]
    exact hα

lemma wp_amp_le (A P R : ℝ) (hH : ∀ θ, 0 ≤ A + P * Real.cos θ + R * Real.sin θ) :
    Real.sqrt (P ^ 2 + R ^ 2) ≤ A := by
  rcases eq_or_lt_of_le (add_nonneg (sq_nonneg P) (sq_nonneg R)) with h | h
  · rw [← h, Real.sqrt_zero]
    have hP2 : P ^ 2 = 0 := by linarith [sq_nonneg P, sq_nonneg R]
    have hR2 : R ^ 2 = 0 := by linarith [sq_nonneg P, sq_nonneg R]
    have hP : P = 0 := (pow_eq_zero_iff (n := 2) (by norm_num)).mp hP2
    have hR : R = 0 := (pow_eq_zero_iff (n := 2) (by norm_num)).mp hR2
    have h0 := hH 0
    rw [hP, hR] at h0
    linarith
  · have hnorm : ‖Complex.mk (-P) (-R)‖ = Real.sqrt (P ^ 2 + R ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_mk]
      congr 1
      ring
    have hpos : 0 < Real.sqrt (P ^ 2 + R ^ 2) := Real.sqrt_pos.mpr h
    have hx0 : Complex.mk (-P) (-R) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hnorm
      linarith
    have hc := Complex.cos_arg hx0
    have hs := Complex.sin_arg (Complex.mk (-P) (-R))
    rw [hnorm] at hc hs
    have key := hH (Complex.arg (Complex.mk (-P) (-R)))
    rw [hc, hs] at key
    have hre : (Complex.mk (-P) (-R)).re = -P := rfl
    have him : (Complex.mk (-P) (-R)).im = -R := rfl
    rw [hre, him] at key
    have hsq := Real.sq_sqrt (le_of_lt h)
    have e : P * (-P / Real.sqrt (P ^ 2 + R ^ 2)) + R * (-R / Real.sqrt (P ^ 2 + R ^ 2))
        = -Real.sqrt (P ^ 2 + R ^ 2) := by
      have e1 : P * (-P / Real.sqrt (P ^ 2 + R ^ 2)) + R * (-R / Real.sqrt (P ^ 2 + R ^ 2))
          = -(Real.sqrt (P ^ 2 + R ^ 2) ^ 2) / Real.sqrt (P ^ 2 + R ^ 2) := by
        rw [hsq]
        ring
      rw [e1, sq, neg_div, mul_self_div_self]
    linarith

lemma wp_gram_add (A B : Matrix (Fin 3) (Fin 3) ℂ) (θ : ℝ) :
    gramPoly (A + B) θ = gramPoly A θ + gramPoly B θ := by
  simp only [gramPoly, Matrix.add_mulVec, dotProduct_add]

lemma wp_gram_smul (c : ℂ) (A : Matrix (Fin 3) (Fin 3) ℂ) (θ : ℝ) :
    gramPoly (c • A) θ = c * gramPoly A θ := by
  simp only [gramPoly, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

lemma wp_gram_rank_one (u : Fin 3 → ℂ) (θ : ℝ) :
    gramPoly (Matrix.vecMulVec u (star u)) θ =
      (Complex.normSq (u 0 * Complex.exp (↑θ * Complex.I) + u 1
          + u 2 * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) : ℂ) := by
  have e0 : Complex.exp (-(Complex.I * ↑θ)) = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
    congr 1
    push_cast
    ring
  have e2 : Complex.exp (Complex.I * ↑θ) = Complex.exp (↑θ * Complex.I) := by
    rw [mul_comm]
  have cz : star (Complex.exp (↑θ * Complex.I)) = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
    show (starRingEnd ℂ) (Complex.exp (↑θ * Complex.I)) = _
    rw [← Complex.exp_conj]
    congr 1
    simp
  have cw : star (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) = Complex.exp (↑θ * Complex.I) := by
    show (starRingEnd ℂ) (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) = _
    rw [← Complex.exp_conj]
    congr 1
    simp
  have hv : vTheta θ =
      ![Complex.exp (((-θ : ℝ) : ℂ) * Complex.I), 1, Complex.exp (↑θ * Complex.I)] := by
    simp only [vTheta, e0, e2]
  rw [← Complex.mul_conj, starRingEnd_apply]
  simp only [gramPoly, hv, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Fin.sum_univ_three,
    Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, star_add, star_mul', star_one, cz, cw]
  ring

lemma wp_normSq_exp (x : ℝ) : Complex.normSq (Complex.exp (↑x * Complex.I)) = 1 := by
  rw [Complex.exp_ofReal_mul_I, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im]
  linear_combination Real.sin_sq_add_cos_sq x

lemma wp_normSq_sub (θ α : ℝ) :
    Complex.normSq (Complex.exp (↑θ * Complex.I) - Complex.exp (↑α * Complex.I)) =
      2 - 2 * Real.cos (θ - α) := by
  rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.add_im,
    Complex.mul_im]
  rw [Real.cos_sub]
  linear_combination Real.sin_sq_add_cos_sq θ + Real.sin_sq_add_cos_sq α

lemma wp_normSq_lin (θ P R S : ℝ) (hS : S ^ 2 = P ^ 2 + R ^ 2) :
    Complex.normSq ((↑S : ℂ) + ((↑P : ℂ) - (↑R : ℂ) * Complex.I)
      * Complex.exp (↑θ * Complex.I)) =
      2 * S ^ 2 + 2 * S * (P * Real.cos θ + R * Real.sin θ) := by
  rw [Complex.exp_ofReal_mul_I, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.add_im,
    Complex.mul_im]
  linear_combination (P ^ 2 + R ^ 2) * Real.sin_sq_add_cos_sq θ - hS

lemma wp_gram_e (θ : ℝ) :
    gramPoly (Matrix.vecMulVec (![0, 1, 0] : Fin 3 → ℂ) (star ![0, 1, 0])) θ
      = ((1 : ℝ) : ℂ) := by
  rw [wp_gram_rank_one]
  have e : (![0, 1, 0] : Fin 3 → ℂ) 0 * Complex.exp (↑θ * Complex.I)
      + (![0, 1, 0] : Fin 3 → ℂ) 1
      + (![0, 1, 0] : Fin 3 → ℂ) 2 * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) = 1 := by
    simp
  rw [e, Complex.normSq_one]

lemma wp_gram_u1 (θ α : ℝ) :
    gramPoly (Matrix.vecMulVec (![1, -Complex.exp (↑α * Complex.I), 0] : Fin 3 → ℂ)
      (star ![1, -Complex.exp (↑α * Complex.I), 0])) θ
      = ((2 - 2 * Real.cos (θ - α) : ℝ) : ℂ) := by
  rw [wp_gram_rank_one, ← wp_normSq_sub θ α]
  congr 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

lemma wp_gram_u2 (θ α P R S : ℝ) (hS : S ^ 2 = P ^ 2 + R ^ 2) :
    gramPoly (Matrix.vecMulVec
      (![(↑P : ℂ) - (↑R : ℂ) * Complex.I,
        (↑S : ℂ) - Complex.exp (↑α * Complex.I) * ((↑P : ℂ) - (↑R : ℂ) * Complex.I),
        -(Complex.exp (↑α * Complex.I) * (↑S : ℂ))] : Fin 3 → ℂ)
      (star ![(↑P : ℂ) - (↑R : ℂ) * Complex.I,
        (↑S : ℂ) - Complex.exp (↑α * Complex.I) * ((↑P : ℂ) - (↑R : ℂ) * Complex.I),
        -(Complex.exp (↑α * Complex.I) * (↑S : ℂ))])) θ
      = (((2 - 2 * Real.cos (θ - α))
          * (2 * S ^ 2 + 2 * S * (P * Real.cos θ + R * Real.sin θ)) : ℝ) : ℂ) := by
  rw [wp_gram_rank_one]
  have hzw : Complex.exp (↑θ * Complex.I) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    push_cast
    ring
  have key : ∀ X : ℂ, X = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)
      * ((Complex.exp (↑θ * Complex.I) - Complex.exp (↑α * Complex.I))
        * ((↑S : ℂ) + ((↑P : ℂ) - (↑R : ℂ) * Complex.I) * Complex.exp (↑θ * Complex.I))) →
      (Complex.normSq X : ℂ) = (((2 - 2 * Real.cos (θ - α))
          * (2 * S ^ 2 + 2 * S * (P * Real.cos θ + R * Real.sin θ)) : ℝ) : ℂ) := by
    rintro X rfl
    rw [Complex.normSq_mul, Complex.normSq_mul, wp_normSq_exp, wp_normSq_sub,
      wp_normSq_lin θ P R S hS, one_mul]
  apply key
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  linear_combination (-(((↑P : ℂ) - (↑R : ℂ) * Complex.I) * Complex.exp (↑θ * Complex.I)
    + (↑S : ℂ) - Complex.exp (↑α * Complex.I) * ((↑P : ℂ) - (↑R : ℂ) * Complex.I))) * hzw

lemma wp_core (F : ℝ → ℝ) (m A P R α : ℝ) (hm0 : 0 ≤ m) (hmin : ∀ θ, m ≤ F θ)
    (hfac : ∀ θ, F θ - m =
      (2 - 2 * Real.cos (θ - α)) * (A + P * Real.cos θ + R * Real.sin θ)) :
    ∃ Q : Matrix (Fin 3) (Fin 3) ℂ, Q.PosSemidef ∧
      ∀ θ : ℝ, ((F θ : ℝ) : ℂ) = gramPoly Q θ := by
  have hH := wp_H_nonneg F m A P R α hmin hfac
  have hAS := wp_amp_le A P R hH
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = Real.sqrt (P ^ 2 + R ^ 2) := ⟨_, rfl⟩
  rw [← hSdef] at hAS
  have hS0 : 0 ≤ S := by
    rw [hSdef]
    exact Real.sqrt_nonneg _
  have hSsq : S ^ 2 = P ^ 2 + R ^ 2 := by
    rw [hSdef]
    exact Real.sq_sqrt (by positivity)
  have hdiv : 0 ≤ 1 / (2 * S) := by positivity
  refine ⟨((m : ℝ) : ℂ) • Matrix.vecMulVec (![0, 1, 0] : Fin 3 → ℂ) (star ![0, 1, 0])
      + ((A - S : ℝ) : ℂ) • Matrix.vecMulVec
          (![1, -Complex.exp (↑α * Complex.I), 0] : Fin 3 → ℂ)
          (star ![1, -Complex.exp (↑α * Complex.I), 0])
      + ((1 / (2 * S) : ℝ) : ℂ) • Matrix.vecMulVec
          (![(↑P : ℂ) - (↑R : ℂ) * Complex.I,
            (↑S : ℂ) - Complex.exp (↑α * Complex.I) * ((↑P : ℂ) - (↑R : ℂ) * Complex.I),
            -(Complex.exp (↑α * Complex.I) * (↑S : ℂ))] : Fin 3 → ℂ)
          (star ![(↑P : ℂ) - (↑R : ℂ) * Complex.I,
            (↑S : ℂ) - Complex.exp (↑α * Complex.I) * ((↑P : ℂ) - (↑R : ℂ) * Complex.I),
            -(Complex.exp (↑α * Complex.I) * (↑S : ℂ))]), ?_, ?_⟩
  · refine (((Matrix.posSemidef_vecMulVec_self_star _).smul ?_).add
      ((Matrix.posSemidef_vecMulVec_self_star _).smul ?_)).add
      ((Matrix.posSemidef_vecMulVec_self_star _).smul ?_)
    · exact Complex.zero_le_real.mpr hm0
    · exact Complex.zero_le_real.mpr (by linarith)
    · exact Complex.zero_le_real.mpr hdiv
  · intro θ
    rw [wp_gram_add, wp_gram_add, wp_gram_smul, wp_gram_smul, wp_gram_smul, wp_gram_e,
      wp_gram_u1, wp_gram_u2 θ α P R S hSsq]
    have hX : (1 / (2 * S)) * (2 * S ^ 2 + 2 * S * (P * Real.cos θ + R * Real.sin θ))
        = S + (P * Real.cos θ + R * Real.sin θ) := by
      rcases eq_or_lt_of_le hS0 with hS | hS
      · have hPR : P ^ 2 + R ^ 2 = 0 := by
          rw [← hSsq, ← hS]
          ring
        have hP2 : P ^ 2 = 0 := by linarith [sq_nonneg P, sq_nonneg R]
        have hR2 : R ^ 2 = 0 := by linarith [sq_nonneg P, sq_nonneg R]
        have hP : P = 0 := (pow_eq_zero_iff (n := 2) (by norm_num)).mp hP2
        have hR : R = 0 := (pow_eq_zero_iff (n := 2) (by norm_num)).mp hR2
        rw [← hS, hP, hR]
        ring
      · rw [show 2 * S ^ 2 + 2 * S * (P * Real.cos θ + R * Real.sin θ)
            = (2 * S) * (S + (P * Real.cos θ + R * Real.sin θ)) by ring,
          ← mul_assoc, one_div_mul_cancel (by positivity), one_mul]
    have hreal : F θ = m * 1 + (A - S) * (2 - 2 * Real.cos (θ - α))
        + 1 / (2 * S) * ((2 - 2 * Real.cos (θ - α))
          * (2 * S ^ 2 + 2 * S * (P * Real.cos θ + R * Real.sin θ))) := by
      linear_combination hfac θ - (2 - 2 * Real.cos (θ - α)) * hX
    rw [hreal]
    push_cast
    ring

theorem wishpool_solution : wishpool_target_prop := by
  intro f hf hpos
  obtain ⟨c0, c1, s1, c2, s2, hfc⟩ := hf
  have hfF : ∀ θ, f θ = wp_F c0 c1 s1 c2 s2 θ := fun θ => hfc θ
  obtain ⟨α, hα⟩ := wp_exists_min c0 c1 s1 c2 s2
  have hD := wp_deriv_zero c0 c1 s1 c2 s2 α hα
  refine wp_core f (f α) (wp_A c1 s1 c2 s2 α) (wp_P c2 s2 α) (wp_R c2 s2 α) α (hpos α) ?_ ?_
  · intro θ
    rw [hfF, hfF]
    exact hα θ
  · intro θ
    rw [hfF, hfF]
    exact wp_factor c0 c1 s1 c2 s2 α θ hD
