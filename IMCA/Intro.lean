import Mathlib

/-!
# Introducción a Lean 4 — desde cero

Lean es un programa que verifica demostraciones matemáticas.
Tú escribes la demostración, Lean dice si es correcta o no.

━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
CÓMO LEER ESTE ARCHIVO:
  - Abre el Infoview (Ctrl+Shift+Enter)
  - Pon el cursor en cualquier línea dentro de un `by`
  - El Infoview muestra la META (⊢) y las HIPÓTESIS
━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-/

-- ══════════════════════════════════════════════
-- PARTE 1: La estructura básica
-- ══════════════════════════════════════════════

/-
Todo teorema en Lean tiene esta forma:

  theorem  NOMBRE  :  LO QUE QUIERES DEMOSTRAR  := by
    táctica 1
    táctica 2
    ...

Los dos puntos `:` se leen como "demuestra que..."
El `by` dice "voy a demostrar esto paso a paso"
-/

-- Este teorema dice: "si P es verdad, entonces P es verdad"
-- (trivial, pero sirve para ver la estructura)
theorem ejemplo1 (P : Prop) (h : P) : P := by
  -- Infoview muestra:
  --   h : P        ← tengo esta hipótesis
  --   ⊢ P          ← necesito demostrar esto
  exact h  -- "la prueba es exactamente h"

/-
  (P : Prop)  →  P es una proposición (puede ser verdad o falso)
  (h : P)     →  h es el NOMBRE que le doy a "P es verdad"
  : P         →  quiero demostrar P
  exact h     →  "ya tengo P, se llama h, listo"
-/


-- ══════════════════════════════════════════════
-- PARTE 2: Implicación  P → Q
-- ══════════════════════════════════════════════

/-
En matemáticas:  "Si llueve, entonces el piso está mojado"
En Lean:         llueve → piso_mojado

Para DEMOSTRAR  P → Q:
  usa `intro h`  (asumes que P es verdad, la llamas h)
  luego demuestras Q

Para USAR  h : P → Q  (que ya tienes):
  si también tienes  hp : P
  entonces  `exact h hp`  te da Q
-/

theorem ejemplo2 (P Q : Prop) (h : P → Q) (hp : P) : Q := by
  -- Infoview:
  --   h  : P → Q    ← tengo: "si P entonces Q"
  --   hp : P        ← tengo: P es verdad
  --   ⊢ Q           ← necesito: Q
  exact h hp
  -- h hp significa: aplico la implicación h al hecho hp
  -- como h dice "P implica Q" y hp dice "P es verdad"
  -- entonces h hp es la prueba de Q

-- Otro ejemplo: demostrar P → P  (si P entonces P)
theorem ejemplo3 (P : Prop) : P → P := by
  -- Infoview: ⊢ P → P
  intro h
  -- intro h  asume que P es verdad y la llama h
  -- Infoview ahora:
  --   h : P
  --   ⊢ P
  exact h


-- ══════════════════════════════════════════════
-- PARTE 3: Y lógico  P ∧ Q  (\and)
-- ══════════════════════════════════════════════

/-
P ∧ Q significa "P es verdad Y Q es verdad"

Para DEMOSTRAR P ∧ Q:
  usa `constructor`  (separa en dos metas: primero P, luego Q)

Para USAR h : P ∧ Q:
  usa `obtain ⟨hp, hq⟩ := h`  (extrae las dos partes)
-/

theorem ejemplo4 (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := by
  constructor
  · exact hp   -- primera meta: P
  · exact hq   -- segunda meta: Q

theorem ejemplo5 (P Q : Prop) (h : P ∧ Q) : Q ∧ P := by
  obtain ⟨hp, hq⟩ := h   -- separo h en sus dos partes
  -- hp : P
  -- hq : Q
  constructor
  · exact hq
  · exact hp


-- ══════════════════════════════════════════════
-- PARTE 4: Existe  ∃  (\exists)
-- ══════════════════════════════════════════════

/-
∃ x, P x  significa "existe algún x tal que P(x) es verdad"

Para DEMOSTRAR ∃ x, P x:
  usa `use 7`  (dices cuál es el x concreto)
  luego demuestras que ese x cumple P
-/

theorem ejemplo6 : ∃ n : ℕ, n > 5 := by
  use 6
  -- Infoview: ⊢ 6 > 5
  norm_num   -- norm_num verifica cálculos numéricos


-- ══════════════════════════════════════════════
-- PARTE 5: Aritmética — ring, linarith, norm_num
-- ══════════════════════════════════════════════

-- `ring`     prueba igualdades algebraicas automáticamente
theorem algebra1 (a b : ℝ) : (a + b)^2 = a^2 + 2*a*b + b^2 := by ring

-- `linarith` prueba desigualdades lineales automáticamente
theorem desigualdad1 (x : ℝ) (h : x > 3) : x > 0 := by linarith

-- `norm_num` verifica cálculos con números concretos
theorem calculo1 : (2 : ℝ) + 2 = 4 := by norm_num


-- ══════════════════════════════════════════════
-- PARTE 6: EJERCICIOS — reemplaza cada sorry
-- ══════════════════════════════════════════════

-- ★ Ejercicio 1: si x > 10 entonces x > 0
-- Hint: usa `linarith`
theorem ej1 (x : ℝ) (h : x > 10) : x > 0 := by
  sorry

-- ★ Ejercicio 2: suma conmutativa
-- Hint: usa `ring`
theorem ej2 (a b : ℝ) : a + b = b + a := by
  sorry

-- ★ Ejercicio 3: existe un natural mayor que 100
-- Hint: `use 101` luego `norm_num`
theorem ej3 : ∃ n : ℕ, n > 100 := by
  sorry

-- ★★ Ejercicio 4: si tenemos P y P→Q entonces Q
-- Hint: `exact h hp`
theorem ej4 (P Q : Prop) (hp : P) (h : P → Q) : Q := by
  sorry

-- ★★ Ejercicio 5: si P∧Q entonces Q∧P
-- Hint: `obtain` luego `constructor`
theorem ej5 (P Q : Prop) (h : P ∧ Q) : Q ∧ P := by
  sorry
