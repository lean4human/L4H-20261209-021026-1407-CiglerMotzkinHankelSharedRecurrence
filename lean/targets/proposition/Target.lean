import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open scoped BigOperators

/-- The weighted Motzkin path sum from height zero to height `k` in `n` steps,
computed by the last step. Horizontal steps have weight `s` at height zero and
`t` above it. Up and down steps have weight one. -/
def CiglerSharedRecurrence.motzkin {R : Type*} [Semiring R] (t s : R) : ℕ → ℕ → R
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k =>
      (if k = 0 then 0 else motzkin t s n (k - 1)) +
        (if k = 0 then s else t) * motzkin t s n k + motzkin t s n (k + 1)

/-- The size-`n` Hankel determinant of column `k` with shift `m` from (1.4).
The empty determinant is one. -/
noncomputable def CiglerSharedRecurrence.hankel {R : Type*} [CommRing R]
    (t s : R) (k m n : ℕ) : R :=
  (Matrix.of fun i j : Fin n => motzkin t s (m + i.val + j.val) k).det

/-- The first sentence of Cigler's Conjecture 2.2, arXiv:2204.09910v4, p. 9.
Both sequences satisfy the same homogeneous linear recurrence with fixed
coefficients and leading coefficient one, starting at index `2 ^ (k + m)`. -/
def wishpool_target_prop : Prop :=
  ∀ k m : ℕ, 0 < k → 0 < m → ∀ t s : ℂ,
    let order := 2 ^ (k + m)
    ∃ c : Fin order → ℂ, ∀ n : ℕ,
      CiglerSharedRecurrence.hankel t 0 k m (n + order) =
        ∑ j : Fin order, c j * CiglerSharedRecurrence.hankel t 0 k m (n + j.val) ∧
      CiglerSharedRecurrence.hankel (t + s) s k m (n + order) =
        ∑ j : Fin order, c j * CiglerSharedRecurrence.hankel (t + s) s k m (n + j.val)
