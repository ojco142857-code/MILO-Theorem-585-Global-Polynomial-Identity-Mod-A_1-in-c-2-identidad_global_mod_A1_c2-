import Teorema585IdentidadGlobalA1C2
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Teorema #585 de MILO — Extensión estructural, extracción de `K_A`, Cauchy–Schwarz y testigos

Motores formales complementarios en Lean 4.36.0 + Mathlib para el Teorema `#585`
(`identidad_global_mod_A1_c2`, Sección 8.9):
1. `generalizacion_anillo_conmutativo_585`: extiende el Teorema `#585` a cualquier anillo
   conmutativo `R` (`CommRing R`).
2. `divisibilidad_y_extraccion_KA_585`: deduce las divisibilidades por `A1` y `F²` y, bajo
   `IsCoprime A1 P` y `A1 ≠ 0`, extrae el entero `KA` tal que `(w0 * m)² - F⁴ Q z0² = A1 * KA`
   y cancela `A1` para obtener exactamente `P² KA = F² (η S A1 + sJ J B1 + 4 sd w0 m z0 I)`.
3. `identidad_norma_SJ_y_cauchy_schwarz_585`: demuestra `(η S)² + (sJ J)² = (ut² + F² z0²)²`
   y la desigualdad de Cauchy–Schwarz `(η S A1 + sJ J B1)² ≤ (ut² + F² z0²)² P² Q`.
4. `testigo_realizacion_y_necesidad_585`: realización entera explícita con `I = 3 ≠ 0`
   (`LHS = RHS = 620`, `KA = 310`) y contraejemplo de necesidad de `hnorm` (`621 ≠ 620`).
5. `teorema_585_maestro`: síntesis unificada del Teorema `#585` y sus motores estructurales.
-/

namespace Teorema585IdentidadGlobalA1C2Verificado

open CuadradosMagicos3x3.Nivel3.Seccion8_9

/-- Motor 1: Generalización sobre cualquier anillo conmutativo `R`. -/
theorem generalizacion_anillo_conmutativo_585
    {R : Type*} [CommRing R]
    (P F Q S J I ut z0 A1 B1 w0 m eta sJ sd : R)
    (hnorm : A1 ^ 2 + B1 ^ 2 = P ^ 2 * Q)
    (hS : eta * S = ut ^ 2 - F ^ 2 * z0 ^ 2)
    (hJ : sJ * J = 2 * F * z0 * ut)
    (hmaster : F ^ 2 * (A1 * ut + B1 * F * z0) ^ 2 + 4 * sd * F ^ 2 * w0 * m * z0 * I * A1
        = P ^ 2 * (w0 * m) ^ 2) :
    P ^ 2 * ((w0 * m) ^ 2 - F ^ 4 * Q * z0 ^ 2) =
      F ^ 2 * A1 * (eta * S * A1 + sJ * J * B1 + 4 * sd * w0 * m * z0 * I) := by
  calc
    P ^ 2 * ((w0 * m) ^ 2 - F ^ 4 * Q * z0 ^ 2)
        = P ^ 2 * (w0 * m) ^ 2 - F ^ 4 * z0 ^ 2 * (P ^ 2 * Q) := by ring
    _ = (F ^ 2 * (A1 * ut + B1 * F * z0) ^ 2 + 4 * sd * F ^ 2 * w0 * m * z0 * I * A1)
          - F ^ 4 * z0 ^ 2 * (A1 ^ 2 + B1 ^ 2) := by rw [← hmaster, ← hnorm]
    _ = F ^ 2 * A1 * ((ut ^ 2 - F ^ 2 * z0 ^ 2) * A1 + (2 * F * z0 * ut) * B1
          + 4 * sd * w0 * m * z0 * I) := by ring
    _ = F ^ 2 * A1 * (eta * S * A1 + sJ * J * B1 + 4 * sd * w0 * m * z0 * I) := by rw [hS, hJ]

/-- Motor 2: Divisibilidades exactas y extracción cancelada de `K_A` para `cota_universal_P_c2`. -/
theorem divisibilidad_y_extraccion_KA_585
    (P F Q S J I ut z0 A1 B1 w0 m eta sJ sd : ℤ)
    (hnorm : A1 ^ 2 + B1 ^ 2 = P ^ 2 * Q)
    (hS : eta * S = ut ^ 2 - F ^ 2 * z0 ^ 2)
    (hJ : sJ * J = 2 * F * z0 * ut)
    (hmaster : F ^ 2 * (A1 * ut + B1 * F * z0) ^ 2 + 4 * sd * F ^ 2 * w0 * m * z0 * I * A1
        = P ^ 2 * (w0 * m) ^ 2) :
    (A1 ∣ P ^ 2 * ((w0 * m) ^ 2 - F ^ 4 * Q * z0 ^ 2)) ∧
    (F ^ 2 ∣ P ^ 2 * ((w0 * m) ^ 2 - F ^ 4 * Q * z0 ^ 2)) ∧
    (IsCoprime A1 P → A1 ≠ 0 →
      ∃ KA : ℤ, (w0 * m) ^ 2 - F ^ 4 * Q * z0 ^ 2 = A1 * KA ∧
        P ^ 2 * KA = F ^ 2 * (eta * S * A1 + sJ * J * B1 + 4 * sd * w0 * m * z0 * I)) := by
  have hid := identidad_global_mod_A1_c2 P F Q S J I ut z0 A1 B1 w0 m eta sJ sd
    hnorm hS hJ hmaster
  have hdvdA1 : A1 ∣ P ^ 2 * ((w0 * m) ^ 2 - F ^ 4 * Q * z0 ^ 2) :=
    ⟨F ^ 2 * (eta * S * A1 + sJ * J * B1 + 4 * sd * w0 * m * z0 * I), by rw [hid]; ring⟩
  have hdvdF2 : F ^ 2 ∣ P ^ 2 * ((w0 * m) ^ 2 - F ^ 4 * Q * z0 ^ 2) :=
    ⟨A1 * (eta * S * A1 + sJ * J * B1 + 4 * sd * w0 * m * z0 * I), by rw [hid]; ring⟩
  refine ⟨hdvdA1, hdvdF2, ?_⟩
  intro hcop hA1
  have hcopP2 : IsCoprime A1 (P ^ 2) := by rw [pow_two]; exact hcop.mul_right hcop
  have hdvd_diff : A1 ∣ (w0 * m) ^ 2 - F ^ 4 * Q * z0 ^ 2 :=
    hcopP2.dvd_of_dvd_mul_left hdvdA1
  rcases hdvd_diff with ⟨KA, hKA⟩
  refine ⟨KA, hKA, ?_⟩
  have hmul : A1 * (P ^ 2 * KA) =
      A1 * (F ^ 2 * (eta * S * A1 + sJ * J * B1 + 4 * sd * w0 * m * z0 * I)) := by
    calc
      A1 * (P ^ 2 * KA) = P ^ 2 * (A1 * KA) := by ring
      _ = P ^ 2 * ((w0 * m) ^ 2 - F ^ 4 * Q * z0 ^ 2) := by rw [← hKA]
      _ = F ^ 2 * A1 * (eta * S * A1 + sJ * J * B1 + 4 * sd * w0 * m * z0 * I) := hid
      _ = A1 * (F ^ 2 * (eta * S * A1 + sJ * J * B1 + 4 * sd * w0 * m * z0 * I)) := by ring
  exact mul_left_cancel₀ hA1 hmul

/-- Motor 3: Identidad de norma de `(η S, sJ J)` y cota exacta de Cauchy–Schwarz. -/
theorem identidad_norma_SJ_y_cauchy_schwarz_585
    (P F Q S J ut z0 A1 B1 eta sJ : ℤ)
    (hnorm : A1 ^ 2 + B1 ^ 2 = P ^ 2 * Q)
    (hS : eta * S = ut ^ 2 - F ^ 2 * z0 ^ 2)
    (hJ : sJ * J = 2 * F * z0 * ut) :
    (eta * S) ^ 2 + (sJ * J) ^ 2 = (ut ^ 2 + F ^ 2 * z0 ^ 2) ^ 2 ∧
    (eta * S * A1 + sJ * J * B1) ^ 2 + (eta * S * B1 - sJ * J * A1) ^ 2 =
      (ut ^ 2 + F ^ 2 * z0 ^ 2) ^ 2 * P ^ 2 * Q ∧
    (eta * S * A1 + sJ * J * B1) ^ 2 ≤ (ut ^ 2 + F ^ 2 * z0 ^ 2) ^ 2 * P ^ 2 * Q := by
  have hSJ : (eta * S) ^ 2 + (sJ * J) ^ 2 = (ut ^ 2 + F ^ 2 * z0 ^ 2) ^ 2 := by
    rw [hS, hJ]; ring
  have hcs : (eta * S * A1 + sJ * J * B1) ^ 2 + (eta * S * B1 - sJ * J * A1) ^ 2 =
      (ut ^ 2 + F ^ 2 * z0 ^ 2) ^ 2 * P ^ 2 * Q := by
    calc
      (eta * S * A1 + sJ * J * B1) ^ 2 + (eta * S * B1 - sJ * J * A1) ^ 2
        = ((eta * S) ^ 2 + (sJ * J) ^ 2) * (A1 ^ 2 + B1 ^ 2) := by ring
      _ = (ut ^ 2 + F ^ 2 * z0 ^ 2) ^ 2 * (P ^ 2 * Q) := by rw [hSJ, hnorm]
      _ = (ut ^ 2 + F ^ 2 * z0 ^ 2) ^ 2 * P ^ 2 * Q := by ring
  exact ⟨hSJ, hcs, by nlinarith [sq_nonneg (eta * S * B1 - sJ * J * A1)]⟩

/-- Motor 4: Realización entera explícita con `I = 3 ≠ 0` (`LHS = RHS = 620`, `KA = 310`)
    y contraejemplo de necesidad de `hnorm` (`Q = 4 → 621 ≠ 620`). -/
theorem testigo_realizacion_y_necesidad_585 :
    -- Testigo de realización no trivial (P=1, F=1, Q=5, A1=2, B1=1, ut=2, z0=1, S=3, J=4, w0=5, m=5, I=3)
    ((2 : ℤ) ^ 2 + 1 ^ 2 = 1 ^ 2 * 5 ∧
     (1 : ℤ) * 3 = 2 ^ 2 - 1 ^ 2 * 1 ^ 2 ∧
     (1 : ℤ) * 4 = 2 * 1 * 1 * 2 ∧
     (1 : ℤ) ^ 2 * (2 * 2 + 1 * 1 * 1) ^ 2 + 4 * 1 * 1 ^ 2 * 5 * 5 * 1 * 3 * 2 = 1 ^ 2 * (5 * 5) ^ 2 ∧
     (1 : ℤ) ^ 2 * ((5 * 5) ^ 2 - 1 ^ 4 * 5 * 1 ^ 2) = 620 ∧
     (1 : ℤ) ^ 2 * 2 * (1 * 3 * 2 + 1 * 4 * 1 + 4 * 1 * 5 * 5 * 1 * 3) = 620 ∧
     (620 : ℤ) = 2 * 310) ∧
    -- Necesidad de hnorm: con Q = 4 (violando A1² + B1² = P² Q), LHS = 621 ≠ 620 = RHS
    ((2 : ℤ) ^ 2 + 1 ^ 2 ≠ 1 ^ 2 * 4 ∧
     (1 : ℤ) ^ 2 * ((5 * 5) ^ 2 - 1 ^ 4 * 4 * 1 ^ 2) ≠
       (1 : ℤ) ^ 2 * 2 * (1 * 3 * 2 + 1 * 4 * 1 + 4 * 1 * 5 * 5 * 1 * 3)) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
          ⟨by norm_num, by norm_num⟩⟩

/-- Teorema Maestro `#585`: síntesis del Teorema `#585` de MILO, extracción de `K_A` y cota Cauchy–Schwarz. -/
theorem teorema_585_maestro
    (P F Q S J I ut z0 A1 B1 w0 m eta sJ sd : ℤ)
    (hnorm : A1 ^ 2 + B1 ^ 2 = P ^ 2 * Q)
    (hS : eta * S = ut ^ 2 - F ^ 2 * z0 ^ 2)
    (hJ : sJ * J = 2 * F * z0 * ut)
    (hmaster : F ^ 2 * (A1 * ut + B1 * F * z0) ^ 2 + 4 * sd * F ^ 2 * w0 * m * z0 * I * A1
        = P ^ 2 * (w0 * m) ^ 2) :
    P ^ 2 * ((w0 * m) ^ 2 - F ^ 4 * Q * z0 ^ 2) =
      F ^ 2 * A1 * (eta * S * A1 + sJ * J * B1 + 4 * sd * w0 * m * z0 * I) ∧
    (IsCoprime A1 P → A1 ≠ 0 →
      ∃ KA : ℤ, (w0 * m) ^ 2 - F ^ 4 * Q * z0 ^ 2 = A1 * KA ∧
        P ^ 2 * KA = F ^ 2 * (eta * S * A1 + sJ * J * B1 + 4 * sd * w0 * m * z0 * I)) ∧
    (eta * S * A1 + sJ * J * B1) ^ 2 ≤ (ut ^ 2 + F ^ 2 * z0 ^ 2) ^ 2 * P ^ 2 * Q := by
  refine ⟨identidad_global_mod_A1_c2 P F Q S J I ut z0 A1 B1 w0 m eta sJ sd hnorm hS hJ hmaster,
          (divisibilidad_y_extraccion_KA_585 P F Q S J I ut z0 A1 B1 w0 m eta sJ sd hnorm hS hJ hmaster).2.2,
          (identidad_norma_SJ_y_cauchy_schwarz_585 P F Q S J ut z0 A1 B1 eta sJ hnorm hS hJ).2.2⟩

#print axioms generalizacion_anillo_conmutativo_585
#print axioms divisibilidad_y_extraccion_KA_585
#print axioms identidad_norma_SJ_y_cauchy_schwarz_585
#print axioms testigo_realizacion_y_necesidad_585
#print axioms teorema_585_maestro

end Teorema585IdentidadGlobalA1C2Verificado
