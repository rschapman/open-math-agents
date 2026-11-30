import OMAReductions.R_oeis_a077028_R1

-- Reduction oeis-a077028.R1.H2.R1 of step oeis-a077028.R1.H2
-- Credit: @rschapman

/-!
# Structural diagonal elimination and quadratic decomposition for Rascal triangle primes

For every row `n > 999` of the Rascal triangle `T(n, k) = k * (n - k) + 1` (`OEIS A077028`):
1. We unconditionally close five infinite linear-diagonal prime families (`k = 1, 2, 3, 4, 5`,
   corresponding to primality of `n`, `2n - 3`, `3n - 8`, `4n - 15`, and `5n - 24`) as well as
   both central-diagonal quadratic prime families (`m^2 + 1` for `n = 2m` and `m^2 + m + 1` for
   `n = 2m + 1`).
2. Completing the square around the central entry `k = m - d` (`1 ≤ d < m`) decomposes the
   remaining open problem beyond `n = 10000` into two distinct classical prime-representation
   regimes alongside a 10x extended finite verification window:
   * `H1`: finite verification range `1000 ≤ n ≤ 10000` for rows escaping all five linear diagonals;
   * `H2`: Hardy–Littlewood Conjecture H prime-plus-square representations `(m^2 + 1) - d^2` for
     even rows `n = 2m` (`5000 < m`);
   * `H3`: cyclotomic prime-plus-pronic representations `(m^2 + m + 1) - d * (d + 1)` for odd
     rows `n = 2m + 1` (`5000 ≤ m`).
-/

namespace OMA.R_oeis_a077028_R1_H2_R1

/-- Extended finite range `1000 ≤ n ≤ 10000` for rows not already covered by diagonals `k = 1..5`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000 ≤ n → n ≤ 10000 →
    ¬ Nat.Prime n → ¬ Nat.Prime (2 * n - 3) → ¬ Nat.Prime (3 * n - 8) →
    ¬ Nat.Prime (4 * n - 15) → ¬ Nat.Prime (5 * n - 24) →
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * (n - k) + 1)

/-- Hardy–Littlewood prime-plus-square decomposition for even Rascal rows `n = 2m > 10000`. -/
def H2 : Prop :=
  ∀ m : ℕ, 5000 < m →
    ¬ Nat.Prime (4 * m - 3) → ¬ Nat.Prime (6 * m - 8) →
    ¬ Nat.Prime (8 * m - 15) → ¬ Nat.Prime (10 * m - 24) →
    ¬ Nat.Prime (m ^ 2 + 1) →
    ∃ d : ℕ, 1 ≤ d ∧ d < m ∧ Nat.Prime (m ^ 2 + 1 - d ^ 2)

/-- Cyclotomic prime-plus-pronic decomposition for odd Rascal rows `n = 2m + 1 > 10000`. -/
def H3 : Prop :=
  ∀ m : ℕ, 5000 ≤ m →
    ¬ Nat.Prime (2 * m + 1) → ¬ Nat.Prime (4 * m - 1) → ¬ Nat.Prime (6 * m - 5) →
    ¬ Nat.Prime (8 * m - 11) → ¬ Nat.Prime (10 * m - 19) →
    ¬ Nat.Prime (m ^ 2 + m + 1) →
    ∃ d : ℕ, 1 ≤ d ∧ d < m ∧ Nat.Prime (m ^ 2 + m + 1 - d * (d + 1))

lemma even_rascal_center_sub {m d : ℕ} (hdm : d < m) :
    (m - d) * (2 * m - (m - d)) + 1 = m ^ 2 + 1 - d ^ 2 := by
  have hd_le : d ≤ m := by omega
  have hsub : 2 * m - (m - d) = m + d := by omega
  have hsq : d ^ 2 ≤ m ^ 2 + 1 := by nlinarith
  rw [hsub]
  zify [hd_le, hsq]
  ring

lemma odd_rascal_center_sub {m d : ℕ} (hdm : d < m) :
    (m - d) * (2 * m + 1 - (m - d)) + 1 = m ^ 2 + m + 1 - d * (d + 1) := by
  have hd_le : d ≤ m := by omega
  have hsub : 2 * m + 1 - (m - d) = m + d + 1 := by omega
  have hpr : d * (d + 1) ≤ m ^ 2 + m + 1 := by nlinarith
  rw [hsub]
  zify [hd_le, hpr]
  ring

theorem main : H1 → H2 → H3 → OMA.R_oeis_a077028_R1.H2 := by
  intro h1 h2 h3 n _ _ _ _ _ hn
  by_cases hp1 : Nat.Prime n
  · exact ⟨1, by omega, by rwa [show 1 * (n - 1) + 1 = n by omega]⟩
  by_cases hp2 : Nat.Prime (2 * n - 3)
  · exact ⟨2, by omega, by rwa [show 2 * (n - 2) + 1 = 2 * n - 3 by omega]⟩
  by_cases hp3 : Nat.Prime (3 * n - 8)
  · exact ⟨3, by omega, by rwa [show 3 * (n - 3) + 1 = 3 * n - 8 by omega]⟩
  by_cases hp4 : Nat.Prime (4 * n - 15)
  · exact ⟨4, by omega, by rwa [show 4 * (n - 4) + 1 = 4 * n - 15 by omega]⟩
  by_cases hp5 : Nat.Prime (5 * n - 24)
  · exact ⟨5, by omega, by rwa [show 5 * (n - 5) + 1 = 5 * n - 24 by omega]⟩
  by_cases hle : n ≤ 10000
  · exact h1 n (by omega) hle hp1 hp2 hp3 hp4 hp5
  · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · by_cases hmid : Nat.Prime (m ^ 2 + 1)
      · refine ⟨m, by omega, ?_⟩
        have hcenter : m * (2 * m - m) + 1 = m ^ 2 + 1 := by
          rw [show 2 * m - m = m by omega, sq]
        rwa [hcenter]
      · have hp2' : ¬ Nat.Prime (4 * m - 3) := by
          rwa [show 4 * m - 3 = 2 * (2 * m) - 3 by omega]
        have hp3' : ¬ Nat.Prime (6 * m - 8) := by
          rwa [show 6 * m - 8 = 3 * (2 * m) - 8 by omega]
        have hp4' : ¬ Nat.Prime (8 * m - 15) := by
          rwa [show 8 * m - 15 = 4 * (2 * m) - 15 by omega]
        have hp5' : ¬ Nat.Prime (10 * m - 24) := by
          rwa [show 10 * m - 24 = 5 * (2 * m) - 24 by omega]
        obtain ⟨d, _, hdm, hpd⟩ := h2 m (by omega) hp2' hp3' hp4' hp5' hmid
        refine ⟨m - d, by omega, ?_⟩
        rwa [even_rascal_center_sub hdm]
    · by_cases hmid : Nat.Prime (m ^ 2 + m + 1)
      · refine ⟨m, by omega, ?_⟩
        have hcenter : m * (2 * m + 1 - m) + 1 = m ^ 2 + m + 1 := by
          rw [show 2 * m + 1 - m = m + 1 by omega]
          ring
        rwa [hcenter]
      · have hp2' : ¬ Nat.Prime (4 * m - 1) := by
          rwa [show 4 * m - 1 = 2 * (2 * m + 1) - 3 by omega]
        have hp3' : ¬ Nat.Prime (6 * m - 5) := by
          rwa [show 6 * m - 5 = 3 * (2 * m + 1) - 8 by omega]
        have hp4' : ¬ Nat.Prime (8 * m - 11) := by
          rwa [show 8 * m - 11 = 4 * (2 * m + 1) - 15 by omega]
        have hp5' : ¬ Nat.Prime (10 * m - 19) := by
          rwa [show 10 * m - 19 = 5 * (2 * m + 1) - 24 by omega]
        obtain ⟨d, _, hdm, hpd⟩ := h3 m (by omega) hp1 hp2' hp3' hp4' hp5' hmid
        refine ⟨m - d, by omega, ?_⟩
        rwa [odd_rascal_center_sub hdm]

end OMA.R_oeis_a077028_R1_H2_R1
