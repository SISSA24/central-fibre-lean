import Mathlib.Algebra.Group.Pi.Basic

/-!
# CF029 · Étape 1 · Torsion (Claude)

Comptage signé : `signed xs s` compte les choix de signes `ε` avec `∑ εᵢ xsᵢ = s`.
C'est la définition `signed` de CF028, posée ici sur tout type muni de `+`, `-`, `0`.
Pour des colonnes augmentées `(g, 1)`, la cible `0` est le centre et la dernière
coordonnée nulle est la condition de demi-cardinal.

Contenu :
* `signed_map`, `signed_map_off` : transport exact du comptage par une application
  additive injective (lemme de relèvement, toute dimension) ;
* `failure_lifts`, `centre_map`, `dominance_iff_of_map` : un échec de domination centrale
  se relève, et la domination se lit indifféremment avant ou après relèvement ;
* deux témoins tordus en dimension 4, le témoin étoilé `n₀ = 3`, le témoin `30 < 31` ;
* un relèvement explicite d'un témoin en dimension 5.

Aucun `sorry`, `admit`, `native_decide` ni axiome nouveau.
-/

namespace CF029

/-- Comptage signé. -/
def signed {G : Type*} [Add G] [Sub G] [Zero G] [DecidableEq G] : List G → G → ℕ
  | [], s => if s = 0 then 1 else 0
  | a :: xs, s => signed xs (s - a) + signed xs (s + a)

/-- Application additive injective entre deux types munis de `+`, `-`, `0`. -/
structure Lift (G H : Type*) [Add G] [Sub G] [Zero G] [Add H] [Sub H] [Zero H] where
  toFun : G → H
  map_add : ∀ a b, toFun (a + b) = toFun a + toFun b
  map_sub : ∀ a b, toFun (a - b) = toFun a - toFun b
  map_zero : toFun 0 = 0
  inj : Function.Injective toFun

section Transport

variable {G H : Type*} [Add G] [Sub G] [Zero G] [DecidableEq G]
  [Add H] [Sub H] [Zero H] [DecidableEq H]

/-- Lemme de relèvement : une application additive injective conserve chaque fibre. -/
theorem signed_map (L : Lift G H) :
    ∀ (xs : List G) (s : G), signed (xs.map L.toFun) (L.toFun s) = signed xs s
  | [], s => by
      by_cases h : s = 0
      · subst h; simp [signed, L.map_zero]
      · have h' : L.toFun s ≠ 0 := fun e => h (L.inj (by rw [e, L.map_zero]))
        simp [signed, h, h']
  | a :: xs, s => by
      simp only [List.map_cons, signed]
      rw [← L.map_sub, ← L.map_add, signed_map L xs, signed_map L xs]

/-- Hors de l'image, la fibre relevée est vide (lois de groupe utilisées dans `H`). -/
theorem signed_map_off (L : Lift G H)
    (hH₁ : ∀ u x : H, u - x + x = u) (hH₂ : ∀ u x : H, u + x - x = u) :
    ∀ (xs : List G) (u : H), (∀ s, L.toFun s ≠ u) → signed (xs.map L.toFun) u = 0
  | [], u, h => by
      have : u ≠ 0 := fun hu => h 0 (by rw [L.map_zero, hu])
      simp [signed, this]
  | a :: xs, u, h => by
      simp only [List.map_cons, signed]
      rw [signed_map_off L hH₁ hH₂ xs (u - L.toFun a)
            (fun s hs => h (s + a) (by rw [L.map_add, hs, hH₁])),
        signed_map_off L hH₁ hH₂ xs (u + L.toFun a)
            (fun s hs => h (s - a) (by rw [L.map_sub, hs, hH₂]))]

/-- L'accessibilité du centre est conservée. -/
theorem centre_map (L : Lift G H) (xs : List G) :
    signed (xs.map L.toFun) 0 = signed xs 0 := by
  rw [← L.map_zero, signed_map L]

/-- Un échec de domination centrale se relève. -/
theorem failure_lifts (L : Lift G H) (xs : List G) (t : G)
    (h : signed xs 0 < signed xs t) :
    signed (xs.map L.toFun) 0 < signed (xs.map L.toFun) (L.toFun t) := by
  rw [centre_map L, signed_map L]; exact h

/-- La domination centrale est équivalente avant et après relèvement. -/
theorem dominance_iff_of_map (L : Lift G H)
    (hH₁ : ∀ u x : H, u - x + x = u) (hH₂ : ∀ u x : H, u + x - x = u) (xs : List G) :
    (∀ u, signed (xs.map L.toFun) u ≤ signed (xs.map L.toFun) 0) ↔
      (∀ t, signed xs t ≤ signed xs 0) := by
  constructor
  · intro h t
    have := h (L.toFun t)
    rwa [signed_map L, centre_map L] at this
  · intro h u
    by_cases hu : ∃ s, L.toFun s = u
    · obtain ⟨s, rfl⟩ := hu
      rw [signed_map L, centre_map L]; exact h s
    · have hu' : ∀ s, L.toFun s ≠ u := fun s hs => hu ⟨s, hs⟩
      rw [signed_map_off L hH₁ hH₂ xs u hu']; exact Nat.zero_le _

end Transport

/-! ## Témoins en dimension 4 (colonnes augmentées `(b₀,b₁,b₂,b₃,1)`, type `Fin 5 → ℤ`) -/

abbrev V4 := Fin 5 → ℤ
abbrev V5 := Fin 6 → ℤ

instance : DecidableEq V4 := fun f g =>
  decidable_of_iff (f 0 = g 0 ∧ f 1 = g 1 ∧ f 2 = g 2 ∧ f 3 = g 3 ∧ f 4 = g 4) (by
    constructor
    · rintro ⟨h0, h1, h2, h3, h4⟩; funext i
      match i with
      | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | 4 => exact h4
    · rintro rfl; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)

instance : DecidableEq V5 := fun f g =>
  decidable_of_iff (f 0 = g 0 ∧ f 1 = g 1 ∧ f 2 = g 2 ∧ f 3 = g 3 ∧ f 4 = g 4 ∧ f 5 = g 5) (by
    constructor
    · rintro ⟨h0, h1, h2, h3, h4, h5⟩; funext i
      match i with
      | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | 4 => exact h4
      | 5 => exact h5
    · rintro rfl; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-- Vecteur `(a,b,c,d,e)`. -/
def v4 (a b c d e : ℤ) : V4 := fun i =>
  match i with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e

/-- Profil `g` de `{0,1}⁴`, ligne 1 au bit faible, augmenté du cardinal. -/
def aug (g : ℕ) : V4 :=
  v4 (g % 2 : ℕ) ((g / 2) % 2 : ℕ) ((g / 4) % 2 : ℕ) ((g / 8) % 2 : ℕ) 1

/-- Plan tordu « tétraèdre + ligne constante » {0,3,5,6}, habillé de 8,8,9,9. -/
def W1 : List V4 := [0, 3, 5, 6, 8, 8, 9, 9].map aug
/-- Plan tordu « ligne redoublée » {4,7,9,10}, habillé de 0,0,1,1. -/
def W2 : List V4 := [0, 0, 1, 1, 4, 7, 9, 10].map aug
/-- Étoile (n₀ = 3, cinq singletons). -/
def S3 : List V4 := [0, 0, 0, 15, 1, 2, 4, 8].map aug
/-- Étoile (5, 1, 3, 1, 1, 1) : témoin 30 < 31 de Codex. -/
def S30 : List V4 := [0, 0, 0, 0, 0, 15, 1, 1, 1, 2, 4, 8].map aug

theorem W1_fails : signed W1 0 = 2 ∧ signed W1 (v4 0 0 (-2) 0 0) = 4 := by decide
theorem W2_fails : signed W2 0 = 2 ∧ signed W2 (v4 0 0 2 (-2) 0) = 4 := by decide
theorem S3_fails : signed S3 0 = 2 ∧ signed S3 (v4 2 0 0 0 0) = 3 := by decide
theorem S30_fails : signed S30 0 = 30 ∧ signed S30 (v4 (-2) 0 0 0 0) = 31 := by decide

/-! ## Relèvement explicite en dimension 5 : ajout d'une ligne complémentaire de la ligne 1 -/

/-- `(x₀,x₁,x₂,x₃,c) ↦ (x₀,x₁,x₂,x₃,c - x₀,c)` : la nouvelle ligne vaut `1 - b₀`. -/
def liftFun (v : V4) : V5 := fun i =>
  match i with
  | 0 => v 0 | 1 => v 1 | 2 => v 2 | 3 => v 3 | 4 => v 4 - v 0 | 5 => v 4

def liftC : Lift V4 V5 where
  toFun := liftFun
  map_add a b := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 5 => rfl
    | 4 => show a 4 + b 4 - (a 0 + b 0) = (a 4 - a 0) + (b 4 - b 0); omega
  map_sub a b := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 5 => rfl
    | 4 => show a 4 - b 4 - (a 0 - b 0) = (a 4 - a 0) - (b 4 - b 0); omega
  map_zero := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 5 => rfl
    | 4 => show (0 : ℤ) - 0 = 0; omega
  inj a b h := by
    have e : ∀ i, liftFun a i = liftFun b i := fun i => congrFun h i
    funext i
    match i with
    | 0 => exact e 0 | 1 => exact e 1 | 2 => exact e 2 | 3 => exact e 3 | 4 => exact e 5

/-- Le témoin W1 relevé en dimension 5 échoue encore : 2 < 4. -/
theorem W1_lifted_fails :
    signed (W1.map liftC.toFun) 0 < signed (W1.map liftC.toFun) (liftC.toFun (v4 0 0 (-2) 0 0)) :=
  failure_lifts liftC W1 _ (by rw [W1_fails.1, W1_fails.2]; decide)

end CF029

#print axioms CF029.signed_map
#print axioms CF029.signed_map_off
#print axioms CF029.failure_lifts
#print axioms CF029.dominance_iff_of_map
#print axioms CF029.W1_fails
#print axioms CF029.W2_fails
#print axioms CF029.S3_fails
#print axioms CF029.S30_fails
#print axioms CF029.W1_lifted_fails
