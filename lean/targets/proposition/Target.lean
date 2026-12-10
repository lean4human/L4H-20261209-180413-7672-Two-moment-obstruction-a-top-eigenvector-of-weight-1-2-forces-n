import Mathlib

-- note.tex §1: "A correlation matrix is a real symmetric positive semidefinite matrix
-- $C$ with $C_{ii}=1$."
def IsCorrMat {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  C.PosSemidef ∧ ∀ i, C i i = 1

-- note.tex eq:moments: c(C) = 2/(n(n-1)) * sum_{i>j} C_ij
noncomputable def meanCorr {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  2 / ((n : ℝ) * ((n : ℝ) - 1)) * ∑ i : Fin n, ∑ j : Fin n, if j < i then C i j else 0

-- note.tex eq:moments: sigma(C) >= 0 with
-- sigma(C)^2 = 2/(n(n-1)) * sum_{i>j} C_ij^2 - c(C)^2
noncomputable def stdCorr {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt (2 / ((n : ℝ) * ((n : ℝ) - 1)) *
    (∑ i : Fin n, ∑ j : Fin n, if j < i then C i j ^ 2 else 0) - meanCorr C ^ 2)

-- note.tex §1: orthonormal eigenbasis C v_j = λ_j v_j; the columns of `v` are the v_j.
def IsOrthEigenbasis {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (v : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) : Prop :=
  v.transpose * v = 1 ∧ C * v = v * Matrix.diagonal lam

-- note.tex §1: w_j = <v_j, δ_n>^2 with δ_n = (1,...,1)/sqrt n
noncomputable def weight {n : ℕ} (v : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : ℝ :=
  (∑ k : Fin n, v k j) ^ 2 / (n : ℝ)

-- note.tex §1: G(C): for every orthonormal eigenbasis and every index of a maximal
-- eigenvalue, another index has a strictly larger weight.
def WGap {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (v : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ), IsOrthEigenbasis C v lam →
    ∀ i : Fin n, (∀ j, lam j ≤ lam i) → ∃ j : Fin n, j ≠ i ∧ weight v i < weight v j

-- Proposition 2 (prop:obstruction)
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ C : Matrix (Fin n) (Fin n) ℝ, IsCorrMat C → 0 < meanCorr C →
    ((∃ (v : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ), IsOrthEigenbasis C v lam ∧
        ∃ i : Fin n, (∀ j, lam j ≤ lam i) ∧ weight v i ≤ 1 / 2) →
      ((n : ℝ) / ((n : ℝ) - 2) * meanCorr C ^ 2 ≤ stdCorr C ^ 2 ∧
       meanCorr C ≤ ((n : ℝ) - 2) / (2 * ((n : ℝ) - 1)))) ∧
    (WGap C → meanCorr C < stdCorr C ∧ meanCorr C < 1 / 2)
