import Target
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped BigOperators
open CiglerSharedRecurrence

private theorem motzkin_intCast (t s : ℤ) (n k : ℕ) :
    motzkin (t : ℂ) (s : ℂ) n k = ((motzkin (R := ℤ) t s n k : ℤ) : ℂ) := by
  induction n generalizing k with
  | zero => by_cases h : k = 0 <;> simp [motzkin, h]
  | succ n ih =>
    by_cases h : k = 0 <;> simp [motzkin, h, ih]

private theorem hankel_intCast (t s : ℤ) (k m n : ℕ) :
    hankel (t : ℂ) (s : ℂ) k m n = ((hankel (R := ℤ) t s k m n : ℤ) : ℂ) := by
  let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => motzkin t s (m + i.val + j.val) k
  change _ = (Int.castRingHom ℂ) A.det
  rw [RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => motzkin_intCast t s _ _)

/-- Laplace expansion with a recursive sum over columns. -/
private def laplaceDet : (n : ℕ) → Matrix (Fin n) (Fin n) ℤ → ℤ
  | 0, _ => 1
  | n + 1, A =>
      let terms := fun j : Fin (n + 1) =>
        (-1 : ℤ) ^ j.val * A 0 j * laplaceDet n (A.submatrix Fin.succ j.succAbove)
      (List.ofFn terms).sum

private theorem laplaceDet_eq_det (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    laplaceDet n A = A.det := by
  induction n with
  | zero => simp [laplaceDet]
  | succ n ih =>
    rw [laplaceDet, Matrix.det_succ_row_zero]
    simp [ih, Fin.sum_univ_succ, List.sum_ofFn]

private theorem a_values (n : Fin 6) :
    hankel (1 : ℤ) 0 1 1 n.val = (![1, 1, 2, 3, 3, 4] : Fin 6 → ℤ) n := by
  unfold hankel
  rw [← laplaceDet_eq_det]
  fin_cases n <;> decide +kernel

private theorem b_values (n : Fin 6) :
    hankel (2 : ℤ) 1 1 1 n.val = (![1, 1, 0, -1, -1, 0] : Fin 6 → ℤ) n := by
  unfold hankel
  rw [← laplaceDet_eq_det]
  fin_cases n <;> decide +kernel

private theorem a_values_complex (n : Fin 6) :
    hankel (1 : ℂ) 0 1 1 n.val = ((![1, 1, 2, 3, 3, 4] : Fin 6 → ℤ) n : ℂ) := by
  simpa only [Int.cast_zero, Int.cast_one] using
    (hankel_intCast 1 0 1 1 n.val).trans (congrArg (fun x : ℤ => (x : ℂ)) (a_values n))

private theorem b_values_complex (n : Fin 6) :
    hankel (2 : ℂ) 1 1 1 n.val = ((![1, 1, 0, -1, -1, 0] : Fin 6 → ℤ) n : ℂ) := by
  simpa only [Int.cast_ofNat, Int.cast_one] using
    (hankel_intCast 2 1 1 1 n.val).trans (congrArg (fun x : ℤ => (x : ℂ)) (b_values n))

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨c, hc⟩ := h 1 1 (by decide) (by decide) 1 1
  change ∀ n : ℕ,
    hankel (1 : ℂ) 0 1 1 (n + 4) = ∑ j : Fin 4, c j * hankel (1 : ℂ) 0 1 1 (n + j.val) ∧
    hankel (1 + 1 : ℂ) 1 1 1 (n + 4) = ∑ j : Fin 4, c j * hankel (1 + 1 : ℂ) 1 1 1 (n + j.val)
    at hc
  have ha0 := (hc 0).1
  have hb0 := (hc 0).2
  have ha1 := (hc 1).1
  have hb1 := (hc 1).2
  simp only [Fin.sum_univ_four] at ha0 hb0 ha1 hb1
  have hA (n : ℕ) (hn : n < 6) :
      hankel (1 : ℂ) 0 1 1 n = ((![1, 1, 2, 3, 3, 4] : Fin 6 → ℤ) ⟨n, hn⟩ : ℂ) :=
    a_values_complex ⟨n, hn⟩
  have hB (n : ℕ) (hn : n < 6) :
      hankel (2 : ℂ) 1 1 1 n = ((![1, 1, 0, -1, -1, 0] : Fin 6 → ℤ) ⟨n, hn⟩ : ℂ) :=
    b_values_complex ⟨n, hn⟩
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at ha0 ha1 hb0 hb1
  norm_num at ha0 ha1 hb0 hb1
  simp (disch := decide) only [hA, hB] at ha0 ha1 hb0 hb1
  norm_num at ha0 ha1 hb0 hb1
  -- The sums on the right at offsets zero and one are identical.
  have impossible : (4 : ℂ) = 2 := by
    linear_combination ha1 + hb1 - ha0 - hb0
  norm_num at impossible
