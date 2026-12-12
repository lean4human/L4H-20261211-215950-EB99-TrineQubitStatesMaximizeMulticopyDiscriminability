import Mathlib

open scoped ComplexOrder in
def wishpool_target_prop : Prop :=
  let phase : ℂ := ((-1 : ℂ) + (Real.sqrt 3 : ℂ) * Complex.I) / 2
  let trine : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun j =>
    let vector : Fin 2 → ℂ := ![1, phase ^ j.val]
    (1 / 2 : ℝ) • Matrix.vecMulVec vector (star vector)
  ∀ k : ℕ, 0 < k →
    let JointMatrix := Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ
    let tensorPower : Matrix (Fin 2) (Fin 2) ℂ → JointMatrix :=
      fun state row column =>
        (Finset.univ : Finset (Fin k)).prod fun t =>
          state (finFunctionFinEquiv.symm row t) (finFunctionFinEquiv.symm column t)
    let isPOVM : (Fin 3 → JointMatrix) → Prop := fun measurement =>
      (∀ j : Fin 3, Matrix.PosSemidef (measurement j)) ∧ Finset.univ.sum measurement = 1
    let success :
        (Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) → (Fin 3 → JointMatrix) → ℝ :=
      fun states measurement =>
        (Finset.univ.sum fun j : Fin 3 =>
          (Matrix.trace (tensorPower (states j) * measurement j)).re) / 3
    ∃ trineMeasurement : Fin 3 → JointMatrix, isPOVM trineMeasurement ∧
      ∀ states : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ,
        (∀ j : Fin 3, Matrix.PosSemidef (states j) ∧ Matrix.trace (states j) = 1) →
        ∀ measurement : Fin 3 → JointMatrix, isPOVM measurement →
          success states measurement ≤ success trine trineMeasurement
