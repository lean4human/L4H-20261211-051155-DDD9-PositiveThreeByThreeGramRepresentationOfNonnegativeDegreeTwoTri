import Mathlib

open scoped ComplexOrder Matrix

-- Source §1: a real trigonometric polynomial of degree at most two.
def TrigPolyDegTwo (f : ℝ → ℝ) : Prop :=
  ∃ c0 c1 s1 c2 s2 : ℝ, ∀ θ : ℝ,
    f θ = c0 + c1 * Real.cos θ + s1 * Real.sin θ
      + c2 * Real.cos (2 * θ) + s2 * Real.sin (2 * θ)

-- Source §2: v(θ) = (e^{-iθ}, 1, e^{iθ})^T.
noncomputable def vTheta (θ : ℝ) : Fin 3 → ℂ :=
  ![Complex.exp (-(Complex.I * θ)), 1, Complex.exp (Complex.I * θ)]

-- Source §2: q_Q(θ) = v(θ)^* Q v(θ).
noncomputable def gramPoly (Q : Matrix (Fin 3) (Fin 3) ℂ) (θ : ℝ) : ℂ :=
  star (vTheta θ) ⬝ᵥ (Q *ᵥ vTheta θ)

-- Lemma 2.
def wishpool_target_prop : Prop :=
  ∀ f : ℝ → ℝ, TrigPolyDegTwo f → (∀ θ, 0 ≤ f θ) →
    ∃ Q : Matrix (Fin 3) (Fin 3) ℂ, Q.PosSemidef ∧
      ∀ θ : ℝ, ((f θ : ℝ) : ℂ) = gramPoly Q θ
