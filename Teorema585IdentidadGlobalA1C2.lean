import Mathlib.Tactic.Ring

/-!
# Teorema #585 de MILO (`identidad_global_mod_A1_c2`)

Extracto autocontenido en Lean 4.36.0 + Mathlib de la Sección 8.9
(`FORMAL_N3/AuditoriaSeccion8_9.lean`, líneas 127–143).
-/

namespace CuadradosMagicos3x3.Nivel3.Seccion8_9

/-- Identidad polinómica global módulo A1 en c = 2 con q central (válida para h = 1 y h > 1). -/
theorem identidad_global_mod_A1_c2
    (P F Q S J I ut z0 A1 B1 w0 m eta sJ sd : ℤ)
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

#print axioms identidad_global_mod_A1_c2

end CuadradosMagicos3x3.Nivel3.Seccion8_9
