import Target

open Finset Matrix

private theorem moment_obstruction {n : ℕ} (hn : 3 ≤ n) (μ w : Fin n → ℝ)
    (hμ : ∑ j, μ j = 0) (hμmin : ∀ j, -1 ≤ μ j)
    (hw : ∑ j, w j = 1) (hwpos : ∀ j, 0 ≤ w j)
    (i : Fin n) (hi : ∀ j, μ j ≤ μ i) (hwi : w i ≤ 1/2) (d : ℝ)
    (hd : 0 < d) (hray : ∑ j, μ j * w j = d) :
    (2 * (n : ℝ) / ((n : ℝ)-2) * d ^ 2 ≤ ∑ j, μ j ^ 2) ∧
      2*d ≤ (n : ℝ)-2 := by
  let others := (univ : Finset (Fin n)).erase i
  have hothercard : others.card = n - 1 := by simp [others]
  have hnonempty : others.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨j, hj, hjmax⟩ := exists_max_image others μ hnonempty
  have hji : j ≠ i := (mem_erase.mp hj).1
  let tail := others.erase j
  have htailcard : tail.card = n-2 := by
    simp [tail, card_erase_of_mem hj, hothercard]
    omega
  have hwrest : ∑ k ∈ others, w k = 1 - w i := by
    have h := sum_erase_add (s := univ) w (mem_univ i)
    change (∑ k ∈ others, w k) + w i = _ at h
    rw [hw] at h
    linarith
  have hweighted : d ≤ (μ i + μ j)/2 := by
    have hp := sum_erase_add (s := univ) (fun k => μ k * w k) (mem_univ i)
    change (∑ k ∈ others, μ k*w k) + μ i*w i = _ at hp
    rw [hray] at hp
    calc
      d = μ i*w i + ∑ k ∈ others, μ k*w k := by linarith
      _ ≤ μ i*w i + ∑ k ∈ others, μ j*w k := by
        exact add_le_add le_rfl (sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_right (hjmax k hk) (hwpos k))
      _ = μ i*w i + μ j*(1-w i) := by rw [← mul_sum, hwrest]
      _ ≤ (μ i+μ j)/2 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr (hi j)) (sub_nonneg.mpr hwi)]
  have htailSum : ∑ k ∈ tail, μ k = -(μ i + μ j) := by
    have ha := sum_erase_add (s := univ) μ (mem_univ i)
    have hb := sum_erase_add (s := others) μ hj
    change (∑ k ∈ others, μ k) + μ i = _ at ha
    change (∑ k ∈ tail, μ k) + μ j = _ at hb
    rw [hμ] at ha
    linarith
  have htailsq : ∑ k, μ k ^ 2 =
      μ i ^ 2 + μ j ^ 2 + ∑ k ∈ tail, μ k ^ 2 := by
    have ha := sum_erase_add (s := univ) (fun k => μ k ^ 2) (mem_univ i)
    have hb := sum_erase_add (s := others) (fun k => μ k ^ 2) hj
    change (∑ k ∈ others, μ k ^ 2) + μ i ^ 2 = _ at ha
    change (∑ k ∈ tail, μ k ^ 2) + μ j ^ 2 = _ at hb
    linarith
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < (n : ℝ)-2 := by linarith
  have hncast : ((tail.card : ℕ) : ℝ) = (n : ℝ)-2 := by
    rw [htailcard, Nat.cast_sub (show 2 ≤ n by omega)]
    norm_num
  have hbound : -( (n : ℝ)-2) ≤ ∑ k ∈ tail, μ k := by
    have hh := sum_le_sum (s := tail) (fun k _ => hμmin k)
    simpa [hncast] using hh
  have hCauchy : (μ i+μ j)^2 / ((n : ℝ)-2) ≤ ∑ k ∈ tail, μ k ^ 2 := by
    apply (div_le_iff₀ hden).2
    have hh := sum_mul_sq_le_sq_mul_sq tail (fun k => μ k) (fun _ => (1 : ℝ))
    simp [htailSum, hncast] at hh
    nlinarith only [hh]
  have htop : 0 ≤ μ i + μ j := by linarith
  have hsquare : (2*d)^2 ≤ (μ i+μ j)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have htwo : (μ i+μ j)^2 / 2 ≤ μ i^2+μ j^2 := by
    nlinarith only [sq_nonneg (μ i-μ j)]
  have hsum : (μ i+μ j)^2/2 + (μ i+μ j)^2/((n : ℝ)-2) ≤ ∑ k, μ k^2 := by
    rw [htailsq]
    exact add_le_add htwo hCauchy
  constructor
  · calc
      _ = (2*d)^2/2 + (2*d)^2/((n : ℝ)-2) := by
        field_simp [hden.ne']
        ring
      _ ≤ (μ i+μ j)^2/2 + (μ i+μ j)^2/((n : ℝ)-2) :=
        add_le_add (div_le_div_of_nonneg_right hsquare (by norm_num))
          (div_le_div_of_nonneg_right hsquare hden.le)
      _ ≤ _ := hsum
  · rw [htailSum] at hbound
    linarith

-- Pair the two oriented entries belonging to each off-diagonal position.
private lemma symmetric_sum {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hf : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j, f i j = (∑ i, f i i) + 2 * ∑ i, ∑ j, if j < i then f i j else 0 := by
  have h := sum_sum_Ioi_add_eq_sum_sum_off_diag (α := (Fin n)ᵒᵈ) f
  simp only [← filter_lt_eq_Ioi] at h
  change (∑ i, ∑ j with j < i, (f j i + f i j)) = _ at h
  have hpair : ∀ i j, f j i + f i j = 2 * f i j := by
    intro i j
    rw [hf j i, two_mul]
  simp_rw [hpair] at h
  simp only [← mul_sum, compl_singleton, sum_erase_eq_sub (mem_univ _), sum_sub_distrib] at h
  rw [sum_comm] at h
  change 2 * (∑ i : Fin n, ∑ j with j < i, f i j) =
    (∑ i : Fin n, ∑ j, f i j) - ∑ i : Fin n, f i i at h
  simp only [sum_filter] at h
  exact (eq_sub_iff_add_eq.mp h).symm.trans (add_comm _ _)

private lemma basis_conjugation {n : ℕ} {C v : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} (hv : IsOrthEigenbasis C v lam) :
    v * vᵀ = 1 ∧ vᵀ * C * v = diagonal lam ∧ C = v * diagonal lam * vᵀ := by
  have hright : v * vᵀ = 1 := mul_eq_one_comm.mp hv.1
  refine ⟨hright, ?_, ?_⟩
  · rw [Matrix.mul_assoc, hv.2, ← Matrix.mul_assoc, hv.1, one_mul]
  · rw [← hv.2, Matrix.mul_assoc, hright, mul_one]

private lemma sum_weights {n : ℕ} (hn : (n : ℝ) ≠ 0)
    (v : Matrix (Fin n) (Fin n) ℝ) (hv : v * vᵀ = 1) :
    ∑ j, weight v j = 1 := by
  let e : Fin n → ℝ := fun _ => 1
  have h : (e ᵥ* v) ⬝ᵥ (vᵀ *ᵥ e) = (n : ℝ) := by
    rw [dotProduct_mulVec, vecMul_vecMul, hv, vecMul_one]
    simp [e, dotProduct]
  have hsum : (∑ j, (∑ k, v k j) ^ 2) = (n : ℝ) := by
    simpa [e, dotProduct, vecMul, mulVec, pow_two] using h
  simp only [weight, ← sum_div, hsum, div_self hn]

private lemma rayleigh {n : ℕ} (hn : 3 ≤ n) {C v : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCorrMat C) {lam : Fin n → ℝ} (hCdiag : C = v * diagonal lam * vᵀ) :
    ∑ j, lam j * weight v j = 1 + ((n : ℝ) - 1) * meanCorr C := by
  let e : Fin n → ℝ := fun _ => 1
  have he : e ⬝ᵥ (C *ᵥ e) = ∑ i, ∑ j, C i j := by
    simp [e, dotProduct, mulVec]
  have hediag : e ⬝ᵥ (C *ᵥ e) = ∑ j, lam j * (∑ k, v k j) ^ 2 := by
    rw [hCdiag, ← mulVec_mulVec, dotProduct_mulVec, ← vecMul_vecMul, ← dotProduct_mulVec]
    simp only [e, dotProduct, vecMul, mulVec, transpose_apply, one_mul, mul_one]
    refine sum_congr rfl fun j _ => ?_
    have hd : (∑ k, diagonal lam j k * (∑ i, v i k)) = lam j * (∑ i, v i j) := by
      calc
        _ = diagonal lam j j * (∑ i, v i j) := sum_eq_single j
          (fun k _ h => by rw [diagonal_apply_ne _ h.symm, zero_mul]) (by simp)
        _ = _ := by rw [diagonal_apply_eq]
    rw [hd]
    ring
  have hsym : ∀ i j, C i j = C j i := fun i j => hC.1.isHermitian.isSymm.apply j i
  have hs := symmetric_sum (fun i j => C i j) hsym
  simp only [hC.2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  simp_rw [weight, ← mul_div_assoc]
  rw [← sum_div, ← hediag, he, hs]
  unfold meanCorr
  field_simp

private lemma centered_energy {n : ℕ} (hn : 3 ≤ n)
    {C v : Matrix (Fin n) (Fin n) ℝ} (hC : IsCorrMat C)
    {lam : Fin n → ℝ} (hv : IsOrthEigenbasis C v lam) :
    (∑ j, (lam j - 1)) = 0 ∧
    (∑ j, (lam j - 1) ^ 2) ≤ (n : ℝ) * ((n : ℝ) - 1) *
      (meanCorr C ^ 2 + stdCorr C ^ 2) := by
  obtain ⟨hvv, hdiag, hCdiag⟩ := basis_conjugation hv
  have htrace : ∑ j, lam j = (n : ℝ) := by
    calc
      _ = trace (diagonal lam) := (trace_diagonal _).symm
      _ = trace C := by
        rw [← hdiag, trace_mul_comm, ← Matrix.mul_assoc, hvv, one_mul]
      _ = _ := by simp [Matrix.trace, hC.2]
  have htraceSq : trace (C * C) = ∑ j, lam j ^ 2 := by
    have hCC : C * C = v * (diagonal lam * diagonal lam) * vᵀ := by
      calc
        C * C = (v * diagonal lam * vᵀ) * (v * diagonal lam * vᵀ) := by
          conv_lhs => rw [hCdiag]
        _ = (v * diagonal lam) * (vᵀ * v) * diagonal lam * vᵀ := by
          simp only [Matrix.mul_assoc]
        _ = _ := by rw [hv.1, mul_one, Matrix.mul_assoc v]
    rw [hCC, trace_mul_comm, ← Matrix.mul_assoc, hv.1, one_mul, diagonal_mul_diagonal, trace_diagonal]
    simp [pow_two]
  have hsym : ∀ i j, C i j = C j i := fun i j => hC.1.isHermitian.isSymm.apply j i
  have hsqsum := symmetric_sum (fun i j => C i j ^ 2)
    (fun i j => congrArg (fun x : ℝ => x ^ 2) (hsym i j))
  have hfrob : trace (C * C) = ∑ i, ∑ j, C i j ^ 2 := by
    simp only [trace, diag_apply, mul_apply]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [← hsym i j, pow_two]
  simp only [hC.2, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hsqsum
  have hcenter : ∑ j, (lam j - 1) ^ 2 = 2 * ∑ i, ∑ j, if j < i then C i j ^ 2 else 0 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, one_pow, mul_one,
      ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← htraceSq, hfrob, hsqsum, htrace]
    ring
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < (n : ℝ) * ((n : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  constructor
  · simp [sum_sub_distrib, htrace]
  · let z := 2 / ((n : ℝ) * ((n : ℝ) - 1)) *
        (∑ i, ∑ j, if j < i then C i j ^ 2 else 0) - meanCorr C ^ 2
    have hz : z ≤ stdCorr C ^ 2 := by
      change z ≤ Real.sqrt z ^ 2
      by_cases h : 0 ≤ z
      · rw [Real.sq_sqrt h]
      · exact (le_of_not_ge h).trans (sq_nonneg _)
    have hzplus : meanCorr C ^ 2 + z ≤ meanCorr C ^ 2 + stdCorr C ^ 2 :=
      add_le_add_right hz _
    have hu := mul_le_mul_of_nonneg_left hzplus hden.le
    rw [hcenter]
    refine le_trans ?_ hu
    dsimp only [z]
    rw [add_sub_cancel]
    calc
      _ = ((n : ℝ) * ((n : ℝ) - 1)) *
          (2 / ((n : ℝ) * ((n : ℝ) - 1)) *
            ∑ i, ∑ j, if j < i then C i j ^ 2 else 0) := by
        rw [← mul_assoc, mul_div_cancel₀ _ hden.ne']
      _ ≤ _ := le_rfl

private lemma real_conjTranspose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Aᴴ = Aᵀ := by
  ext i j
  simp

private lemma finite_bounds {n : ℕ} (hn : 3 ≤ n) {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCorrMat C) (hc : 0 < meanCorr C)
    {v : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hv : IsOrthEigenbasis C v lam) (i : Fin n) (hi : ∀ j, lam j ≤ lam i)
    (hw : weight v i ≤ 1 / 2) :
    (n : ℝ) / ((n : ℝ) - 2) * meanCorr C ^ 2 ≤ stdCorr C ^ 2 ∧
      meanCorr C ≤ ((n : ℝ) - 2) / (2 * ((n : ℝ) - 1)) := by
  obtain ⟨hvv, hdiag, hCdiag⟩ := basis_conjugation hv
  obtain ⟨htrace, henergy⟩ := centered_energy hn hC hv
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have hn2 : 0 < (n : ℝ) - 2 := by linarith
  have hpos : PosSemidef (diagonal lam) := by
    rw [← hdiag]
    simpa only [real_conjTranspose] using hC.1.conjTranspose_mul_mul_same v
  have hlower : ∀ j, -1 ≤ lam j - 1 := fun j => by
    have hj : 0 ≤ diagonal lam j j := hpos.diag_nonneg
    simp at hj
    linarith
  have hweight : ∑ j, weight v j = 1 := sum_weights hn0.ne' v hvv
  have hray : ∑ j, (lam j - 1) * weight v j = ((n : ℝ) - 1) * meanCorr C := by
    simp only [sub_mul, sum_sub_distrib, one_mul, hweight, rayleigh hn hC hCdiag]
    ring
  obtain ⟨hvariance, hmean⟩ := moment_obstruction hn (fun j => lam j - 1) (weight v)
    htrace hlower hweight (fun j => div_nonneg (sq_nonneg _) hn0.le) i
    (fun j => sub_le_sub_right (hi j) _) hw _ (mul_pos hn1 hc) hray
  constructor
  · have h := mul_le_mul_of_nonneg_left (hvariance.trans henergy) hn2.le
    have hclear :
        2 * (n : ℝ) * (((n : ℝ) - 1) * meanCorr C) ^ 2 ≤
          ((n : ℝ) - 2) * ((n : ℝ) * ((n : ℝ) - 1) *
          (meanCorr C ^ 2 + stdCorr C ^ 2)) := by
      convert h using 1
      field_simp
    have hcancel :
        2 * ((n : ℝ) - 1) * meanCorr C ^ 2 ≤
          ((n : ℝ) - 2) * (meanCorr C ^ 2 + stdCorr C ^ 2) := by
      apply le_of_mul_le_mul_left _ (mul_pos hn0 hn1)
      convert hclear using 1 <;> ring
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hn2).2
    nlinarith only [hcancel]
  · apply (le_div_iff₀ (mul_pos (by norm_num) hn1)).2
    convert hmean using 1
    ring

private lemma hermitian_basis {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.IsHermitian) :
    ∃ (v : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ), IsOrthEigenbasis C v lam := by
  let u := hC.eigenvectorUnitary
  let v : Matrix (Fin n) (Fin n) ℝ := u
  have hleft : vᵀ * v = 1 := by
    simpa only [v, Matrix.star_eq_conjTranspose, real_conjTranspose] using
      Unitary.coe_star_mul_self u
  have hsplit : C = v * diagonal hC.eigenvalues * vᵀ := by
    simpa only [v, u, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, real_conjTranspose,
      RCLike.ofReal_real_eq_id, Function.id_comp] using hC.spectral_theorem
  refine ⟨v, hC.eigenvalues, hleft, ?_⟩
  conv_lhs => rw [hsplit, Matrix.mul_assoc, hleft, mul_one]

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn C hC hc
  constructor
  · rintro ⟨v, lam, hv, i, hi, hw⟩
    exact finite_bounds hn hC hc hv i hi hw
  · intro hg
    obtain ⟨v, lam, hv⟩ := hermitian_basis hC.1.isHermitian
    have hne : (univ : Finset (Fin n)).Nonempty := by
      exact univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
    obtain ⟨i, _, hi⟩ := exists_max_image univ lam hne
    have hitop : ∀ j, lam j ≤ lam i := fun j => hi j (mem_univ j)
    obtain ⟨j, hji, hj⟩ := hg v lam hv i hitop
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : 0 < (n : ℝ) := by linarith
    have hweight := sum_weights hn0.ne' v (basis_conjugation hv).1
    have hpair : weight v i + weight v j ≤ 1 := by
      have h := sum_le_sum_of_subset_of_nonneg
        (show ({i, j} : Finset (Fin n)) ⊆ univ from subset_univ _)
        (fun k _ _ => show 0 ≤ weight v k from div_nonneg (sq_nonneg _) hn0.le)
      simpa only [sum_pair hji.symm, hweight] using h
    obtain ⟨hs, hm⟩ := finite_bounds hn hC hc hv i hitop (by linarith)
    have hn2 : 0 < (n : ℝ) - 2 := by linarith
    have hn1 : 0 < (n : ℝ) - 1 := by linarith
    have hratio : 1 < (n : ℝ) / ((n : ℝ) - 2) := by
      exact (lt_div_iff₀ hn2).2 (by linarith)
    have hslt : meanCorr C ^ 2 < stdCorr C ^ 2 := by
      calc
        _ = 1 * meanCorr C ^ 2 := (one_mul _).symm
        _ < (n : ℝ) / ((n : ℝ) - 2) * meanCorr C ^ 2 :=
          mul_lt_mul_of_pos_right hratio (pow_pos hc _)
        _ ≤ _ := hs
    constructor
    · have hnonneg : 0 ≤ stdCorr C := Real.sqrt_nonneg _
      by_contra! hge
      exact hslt.not_ge (pow_le_pow_left₀ hnonneg hge _)
    · refine hm.trans_lt ((div_lt_iff₀ (mul_pos (by norm_num) hn1)).2 ?_)
      linarith

#print axioms wishpool_solution
