/-!
# CF-N — Cycle 1 (Gemini) : Dominance sans trou central et témoin A_H6 sans plan tordu

Fichier autonome Lean 4.28.0 (sans dépendance Mathlib, sans `sorry`, `admit`, `native_decide`,
`ofReduceBool` ni axiome supplémentaire).

Contenu :
1. `recomb_signed_eq` : identité exacte de recombinaison K5 sur tout groupe abélien sans 2-torsion
   (hypothèse nécessaire, mise en évidence par la 2-torsion en F_2).
2. `hereditary_hole_free_domination` (Théorème 1) : si aucun résidu pair atteignable `ys` de `xs`
   n'est un trou central (`0 < signed ys 0`), alors `signed xs s ≤ signed xs 0` pour toute cible `s`.
3. `A_H6_fails_CF4` & `H6_no_4cycle` : témoin explicite en dimension 4 (`8` colonnes, noyau `H6` de
   rang 5, codimension 0, mineur 5x5 égal à ±3) violant `CF4` (`2 < 3`) avec zéro 4-cycle binaire.
-/

namespace CFNHoleFree

class AbGroup2TF (G : Type) where
  zero : G
  add : G → G → G
  neg : G → G
  add_assoc : ∀ a b c : G, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : G, add a b = add b a
  zero_add : ∀ a : G, add zero a = a
  add_neg_cancel : ∀ a : G, add a (neg a) = zero
  two_torsion_free : ∀ a : G, add a a = zero → a = zero

namespace AbGroup2TF

def sub {G : Type} [AbGroup2TF G] (a b : G) : G := AbGroup2TF.add a (AbGroup2TF.neg b)

theorem add_zero {G : Type} [AbGroup2TF G] (a : G) : AbGroup2TF.add a AbGroup2TF.zero = a := by
  rw [AbGroup2TF.add_comm, AbGroup2TF.zero_add]

theorem neg_add_cancel {G : Type} [AbGroup2TF G] (a : G) : AbGroup2TF.add (AbGroup2TF.neg a) a = AbGroup2TF.zero := by
  rw [AbGroup2TF.add_comm, AbGroup2TF.add_neg_cancel]

theorem neg_zero {G : Type} [AbGroup2TF G] : AbGroup2TF.neg (G := G) AbGroup2TF.zero = AbGroup2TF.zero := by
  have h := AbGroup2TF.zero_add (AbGroup2TF.neg (G := G) AbGroup2TF.zero)
  rw [AbGroup2TF.add_neg_cancel] at h
  exact h.symm

theorem neg_neg {G : Type} [AbGroup2TF G] (a : G) : AbGroup2TF.neg (AbGroup2TF.neg a) = a := by
  have h1 : AbGroup2TF.add (AbGroup2TF.neg (AbGroup2TF.neg a)) (AbGroup2TF.add (AbGroup2TF.neg a) a) =
      AbGroup2TF.add (AbGroup2TF.neg (AbGroup2TF.neg a)) AbGroup2TF.zero := by rw [neg_add_cancel]
  rw [add_zero, ← AbGroup2TF.add_assoc, neg_add_cancel, AbGroup2TF.zero_add] at h1
  exact h1.symm

theorem neg_add {G : Type} [AbGroup2TF G] (a b : G) :
    AbGroup2TF.neg (AbGroup2TF.add a b) = AbGroup2TF.add (AbGroup2TF.neg a) (AbGroup2TF.neg b) := by
  have h : AbGroup2TF.add (AbGroup2TF.add a b) (AbGroup2TF.add (AbGroup2TF.neg a) (AbGroup2TF.neg b)) =
      AbGroup2TF.zero := by
    calc AbGroup2TF.add (AbGroup2TF.add a b) (AbGroup2TF.add (AbGroup2TF.neg a) (AbGroup2TF.neg b))
        = AbGroup2TF.add a (AbGroup2TF.add b (AbGroup2TF.add (AbGroup2TF.neg a) (AbGroup2TF.neg b))) :=
            AbGroup2TF.add_assoc _ _ _
      _ = AbGroup2TF.add a (AbGroup2TF.add (AbGroup2TF.neg a) (AbGroup2TF.add b (AbGroup2TF.neg b))) := by
            congr 1
            rw [← AbGroup2TF.add_assoc, AbGroup2TF.add_comm b (AbGroup2TF.neg a), AbGroup2TF.add_assoc]
      _ = AbGroup2TF.add a (AbGroup2TF.add (AbGroup2TF.neg a) AbGroup2TF.zero) := by
            rw [AbGroup2TF.add_neg_cancel]
      _ = AbGroup2TF.add a (AbGroup2TF.neg a) := by rw [add_zero]
      _ = AbGroup2TF.zero := AbGroup2TF.add_neg_cancel a
  have h2 : AbGroup2TF.add (AbGroup2TF.neg (AbGroup2TF.add a b))
      (AbGroup2TF.add (AbGroup2TF.add a b) (AbGroup2TF.add (AbGroup2TF.neg a) (AbGroup2TF.neg b))) =
      AbGroup2TF.add (AbGroup2TF.neg (AbGroup2TF.add a b)) AbGroup2TF.zero := by rw [h]
  rw [add_zero, ← AbGroup2TF.add_assoc, neg_add_cancel, AbGroup2TF.zero_add] at h2
  exact h2.symm

theorem add_right_comm {G : Type} [AbGroup2TF G] (a b c : G) :
    AbGroup2TF.add (AbGroup2TF.add a b) c = AbGroup2TF.add (AbGroup2TF.add a c) b := by
  rw [AbGroup2TF.add_assoc, AbGroup2TF.add_comm b c, ← AbGroup2TF.add_assoc]

theorem id1 {G : Type} [AbGroup2TF G] (s d a : G) :
    sub (AbGroup2TF.add s d) a = AbGroup2TF.add (sub s a) d := by
  unfold sub; exact add_right_comm s d (AbGroup2TF.neg a)

theorem id2 {G : Type} [AbGroup2TF G] (s d a : G) :
    sub (sub s d) a = sub (sub s a) d := by
  unfold sub; exact add_right_comm s (AbGroup2TF.neg d) (AbGroup2TF.neg a)

theorem id3 {G : Type} [AbGroup2TF G] (s d a : G) :
    AbGroup2TF.add (AbGroup2TF.add s d) a = AbGroup2TF.add (AbGroup2TF.add s a) d :=
  add_right_comm s d a

theorem id4 {G : Type} [AbGroup2TF G] (s d a : G) :
    AbGroup2TF.add (sub s d) a = sub (AbGroup2TF.add s a) d := by
  unfold sub; exact add_right_comm s (AbGroup2TF.neg d) a

theorem id5 {G : Type} [AbGroup2TF G] (s d a : G) :
    sub (AbGroup2TF.add s d) a = AbGroup2TF.add s (sub d a) := by
  unfold sub; exact AbGroup2TF.add_assoc s d (AbGroup2TF.neg a)

theorem id6 {G : Type} [AbGroup2TF G] (s d a : G) :
    AbGroup2TF.add (sub s d) a = sub s (sub d a) := by
  unfold sub
  rw [neg_add, neg_neg, AbGroup2TF.add_assoc, AbGroup2TF.add_comm (AbGroup2TF.neg d) a]

theorem id7 {G : Type} [AbGroup2TF G] (s d a : G) :
    AbGroup2TF.add (AbGroup2TF.add s d) a = AbGroup2TF.add s (AbGroup2TF.add d a) :=
  AbGroup2TF.add_assoc s d a

theorem id8 {G : Type} [AbGroup2TF G] (s d a : G) :
    sub (sub s d) a = sub s (AbGroup2TF.add d a) := by
  unfold sub
  rw [neg_add, AbGroup2TF.add_assoc]

theorem add_sub_assoc {G : Type} [AbGroup2TF G] (d₁ d₂ a : G) :
    AbGroup2TF.add d₁ (sub d₂ a) = sub (AbGroup2TF.add d₁ d₂) a := by
  unfold sub; rw [AbGroup2TF.add_assoc]

theorem sub_add_assoc {G : Type} [AbGroup2TF G] (d₁ d₂ a : G) :
    AbGroup2TF.add (sub d₁ a) d₂ = sub (AbGroup2TF.add d₁ d₂) a := by
  unfold sub; exact add_right_comm d₁ (AbGroup2TF.neg a) d₂

theorem add_sub_eq_zero_iff {G : Type} [AbGroup2TF G] (s d : G) :
    (AbGroup2TF.add s d = AbGroup2TF.zero ∧ sub s d = AbGroup2TF.zero) ↔
      (s = AbGroup2TF.zero ∧ d = AbGroup2TF.zero) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hsub : sub (AbGroup2TF.add s d) (sub s d) = AbGroup2TF.zero := by
      rw [h1, h2]; unfold sub; rw [neg_zero, add_zero]
    have hdd : AbGroup2TF.add d d = sub (AbGroup2TF.add s d) (sub s d) := by
      unfold sub
      rw [neg_add, neg_neg, AbGroup2TF.add_assoc]
      calc AbGroup2TF.add d d
          = AbGroup2TF.add d (AbGroup2TF.add AbGroup2TF.zero d) := by rw [AbGroup2TF.zero_add]
        _ = AbGroup2TF.add d (AbGroup2TF.add (AbGroup2TF.add s (AbGroup2TF.neg s)) d) := by
            rw [AbGroup2TF.add_neg_cancel]
        _ = AbGroup2TF.add (AbGroup2TF.add s d) (AbGroup2TF.add (AbGroup2TF.neg s) d) := by
            rw [AbGroup2TF.add_comm s d]
            rw [AbGroup2TF.add_assoc d s (AbGroup2TF.add (AbGroup2TF.neg s) d)]
            congr 1
            rw [← AbGroup2TF.add_assoc]
        _ = AbGroup2TF.add s (AbGroup2TF.add d (AbGroup2TF.add (AbGroup2TF.neg s) d)) := by
            rw [AbGroup2TF.add_assoc]
    rw [hsub] at hdd
    have hd0 := AbGroup2TF.two_torsion_free d hdd
    subst hd0
    rw [add_zero] at h1
    exact ⟨h1, rfl⟩
  · rintro ⟨rfl, rfl⟩
    constructor
    · exact add_zero AbGroup2TF.zero
    · unfold sub; rw [neg_zero, add_zero]

end AbGroup2TF

section Core

variable {G : Type} [AbGroup2TF G] [DecidableEq G]

def signed : List G → G → Nat
  | [], s => if s = AbGroup2TF.zero then 1 else 0
  | a :: xs, s => signed xs (AbGroup2TF.sub s a) + signed xs (AbGroup2TF.add s a)

def recomb : List G → G → (List G → Nat) → Nat
  | [], d, f => if d = AbGroup2TF.zero then f [] else 0
  | a :: xs, d, f =>
      recomb xs d (fun ys => f (a :: ys)) +
      recomb xs (AbGroup2TF.sub d a) f +
      recomb xs (AbGroup2TF.add d a) f

def recombStrict : List G → G → (List G → Nat) → Nat
  | [], _, _ => 0
  | a :: xs, d, f =>
      recombStrict xs d (fun ys => f (a :: ys)) +
      recomb xs (AbGroup2TF.sub d a) f +
      recomb xs (AbGroup2TF.add d a) f

theorem recomb_add (xs : List G) (d : G) (f g : List G → Nat) :
    recomb xs d (fun ys => f ys + g ys) = recomb xs d f + recomb xs d g := by
  induction xs generalizing d f g with
  | nil =>
      by_cases h : d = AbGroup2TF.zero <;> simp [recomb, h]
  | cons a xs ih =>
      simp only [recomb]
      rw [ih d (fun ys => f (a :: ys)) (fun ys => g (a :: ys))]
      rw [ih (AbGroup2TF.sub d a) f g]
      rw [ih (AbGroup2TF.add d a) f g]
      omega

theorem recomb_signed_eq (xs : List G) (d s : G) :
    recomb xs d (fun ys => signed ys s) =
      signed xs (AbGroup2TF.add s d) * signed xs (AbGroup2TF.sub s d) := by
  induction xs generalizing d s with
  | nil =>
      simp only [recomb, signed]
      by_cases hd : d = AbGroup2TF.zero
      · subst hd
        rw [AbGroup2TF.add_zero]
        have hsub0 : AbGroup2TF.sub s AbGroup2TF.zero = s := by
          unfold AbGroup2TF.sub; rw [AbGroup2TF.neg_zero, AbGroup2TF.add_zero]
        rw [hsub0]
        by_cases hs : s = AbGroup2TF.zero <;> simp [hs]
      · simp only [hd, ↓reduceIte]
        by_cases hsum : AbGroup2TF.add s d = AbGroup2TF.zero
        · by_cases hdif : AbGroup2TF.sub s d = AbGroup2TF.zero
          · have hpair := (AbGroup2TF.add_sub_eq_zero_iff s d).1 ⟨hsum, hdif⟩
            exact absurd hpair.2 hd
          · simp [hsum, hdif]
        · simp [hsum]
  | cons a xs ih =>
      simp only [recomb, signed]
      rw [AbGroup2TF.id1 s d a, AbGroup2TF.id2 s d a, AbGroup2TF.id3 s d a, AbGroup2TF.id4 s d a]
      have hc1 : AbGroup2TF.add (AbGroup2TF.sub s a) d = AbGroup2TF.add s (AbGroup2TF.sub d a) := by
        rw [← AbGroup2TF.id1, AbGroup2TF.id5]
      have hc2 : AbGroup2TF.sub (AbGroup2TF.add s a) d = AbGroup2TF.sub s (AbGroup2TF.sub d a) := by
        rw [← AbGroup2TF.id4, AbGroup2TF.id6]
      have hc3 : AbGroup2TF.add (AbGroup2TF.add s a) d = AbGroup2TF.add s (AbGroup2TF.add d a) := by
        rw [← AbGroup2TF.id3, AbGroup2TF.id7]
      have hc4 : AbGroup2TF.sub (AbGroup2TF.sub s a) d = AbGroup2TF.sub s (AbGroup2TF.add d a) := by
        rw [← AbGroup2TF.id2, AbGroup2TF.id8]
      have h_mul :
          (signed xs (AbGroup2TF.add (AbGroup2TF.sub s a) d) +
            signed xs (AbGroup2TF.add (AbGroup2TF.add s a) d)) *
          (signed xs (AbGroup2TF.sub (AbGroup2TF.sub s a) d) +
            signed xs (AbGroup2TF.sub (AbGroup2TF.add s a) d)) =
          (signed xs (AbGroup2TF.add (AbGroup2TF.sub s a) d) *
            signed xs (AbGroup2TF.sub (AbGroup2TF.sub s a) d) +
           signed xs (AbGroup2TF.add (AbGroup2TF.add s a) d) *
            signed xs (AbGroup2TF.sub (AbGroup2TF.add s a) d)) +
          signed xs (AbGroup2TF.add s (AbGroup2TF.sub d a)) *
            signed xs (AbGroup2TF.sub s (AbGroup2TF.sub d a)) +
          signed xs (AbGroup2TF.add s (AbGroup2TF.add d a)) *
            signed xs (AbGroup2TF.sub s (AbGroup2TF.add d a)) := by
        have hm := Nat.mul_add
          (signed xs (AbGroup2TF.add (AbGroup2TF.sub s a) d) +
            signed xs (AbGroup2TF.add (AbGroup2TF.add s a) d))
          (signed xs (AbGroup2TF.sub (AbGroup2TF.sub s a) d))
          (signed xs (AbGroup2TF.sub (AbGroup2TF.add s a) d))
        rw [hm, Nat.add_mul, Nat.add_mul, ← hc1, ← hc2, ← hc3, ← hc4]
        omega
      rw [h_mul, ← ih d (AbGroup2TF.sub s a), ← ih d (AbGroup2TF.add s a),
          ← ih (AbGroup2TF.sub d a) s, ← ih (AbGroup2TF.add d a) s, ← recomb_add]

theorem recomb_split_zero (xs : List G) (f : List G → Nat) :
    recomb xs AbGroup2TF.zero f = f xs + recombStrict xs AbGroup2TF.zero f := by
  induction xs generalizing f with
  | nil => simp [recomb, recombStrict]
  | cons a xs ih =>
      simp only [recomb, recombStrict]
      rw [ih (fun ys => f (a :: ys))]
      omega

inductive SubDiff : List G → List G → G → Prop where
  | nil : SubDiff [] [] AbGroup2TF.zero
  | keep {a xs ys d} : SubDiff xs ys d → SubDiff (a :: xs) (a :: ys) d
  | left {a xs ys d} : SubDiff xs ys (AbGroup2TF.sub d a) → SubDiff (a :: xs) ys d
  | right {a xs ys d} : SubDiff xs ys (AbGroup2TF.add d a) → SubDiff (a :: xs) ys d

omit [DecidableEq G] in
theorem SubDiff.length_le {xs ys : List G} {d : G} (h : SubDiff xs ys d) :
    ys.length ≤ xs.length := by
  induction h with
  | nil => exact Nat.le_refl 0
  | keep _ ih => exact Nat.succ_le_succ ih
  | left _ ih => exact Nat.le_trans ih (Nat.le_succ _)
  | right _ ih => exact Nat.le_trans ih (Nat.le_succ _)

omit [DecidableEq G] in
theorem SubDiff.trans {xs ys zs : List G} {d₁ d₂ : G}
    (h₁ : SubDiff xs ys d₁) (h₂ : SubDiff ys zs d₂) :
    SubDiff xs zs (AbGroup2TF.add d₁ d₂) := by
  induction h₁ generalizing zs d₂ with
  | nil =>
      cases h₂
      simpa [AbGroup2TF.zero_add] using SubDiff.nil
  | keep _ ih =>
      cases h₂ with
      | keep h₂' => exact SubDiff.keep (ih h₂')
      | left h₂' =>
          apply SubDiff.left
          rw [← AbGroup2TF.add_sub_assoc]
          exact ih h₂'
      | right h₂' =>
          apply SubDiff.right
          rw [AbGroup2TF.add_assoc]
          exact ih h₂'
  | left _ ih =>
      apply SubDiff.left
      rw [← AbGroup2TF.sub_add_assoc]
      exact ih h₂
  | right _ ih =>
      apply SubDiff.right
      rw [← AbGroup2TF.add_right_comm]
      exact ih h₂

omit [DecidableEq G] in
theorem SubDiff.zero_trans {xs ys zs : List G}
    (h₁ : SubDiff xs ys AbGroup2TF.zero) (h₂ : SubDiff ys zs AbGroup2TF.zero) :
    SubDiff xs zs AbGroup2TF.zero := by
  have h := SubDiff.trans h₁ h₂
  rwa [AbGroup2TF.zero_add] at h

omit [DecidableEq G] in
theorem SubDiff.refl (xs : List G) : SubDiff xs xs AbGroup2TF.zero := by
  induction xs with
  | nil => exact SubDiff.nil
  | cons a xs ih => exact SubDiff.keep ih

theorem recomb_le_of_pointwise (xs : List G) (d : G) (f g : List G → Nat)
    (h : ∀ ys, SubDiff xs ys d → f ys ≤ g ys) :
    recomb xs d f ≤ recomb xs d g := by
  induction xs generalizing d f g with
  | nil =>
      by_cases hd : d = AbGroup2TF.zero
      · subst hd; simp only [recomb, ↓reduceIte]; exact h [] SubDiff.nil
      · simp [recomb, hd]
  | cons a xs ih =>
      simp only [recomb]
      have h1 := ih d (fun ys => f (a :: ys)) (fun ys => g (a :: ys))
        (fun ys hy => h (a :: ys) (SubDiff.keep hy))
      have h2 := ih (AbGroup2TF.sub d a) f g (fun ys hy => h ys (SubDiff.left hy))
      have h3 := ih (AbGroup2TF.add d a) f g (fun ys hy => h ys (SubDiff.right hy))
      omega

theorem recombStrict_le_of_pointwise (xs : List G) (d : G) (f g : List G → Nat)
    (h : ∀ ys, SubDiff xs ys d → ys.length < xs.length → f ys ≤ g ys) :
    recombStrict xs d f ≤ recombStrict xs d g := by
  induction xs generalizing d f g with
  | nil => simp [recombStrict]
  | cons a xs ih =>
      simp only [recombStrict]
      have h1 := ih d (fun ys => f (a :: ys)) (fun ys => g (a :: ys))
        (fun ys hy hl => h (a :: ys) (SubDiff.keep hy) (Nat.succ_lt_succ hl))
      have h2 := recomb_le_of_pointwise xs (AbGroup2TF.sub d a) f g
        (fun ys hy => h ys (SubDiff.left hy) (Nat.lt_succ_of_le hy.length_le))
      have h3 := recomb_le_of_pointwise xs (AbGroup2TF.add d a) f g
        (fun ys hy => h ys (SubDiff.right hy) (Nat.lt_succ_of_le hy.length_le))
      omega

private theorem sq_sub_le_sq_sub {a b : Nat} (ha : 0 < a) (hle : b * b - b ≤ a * a - a) :
    b ≤ a := by
  exact Nat.le_of_not_lt (fun hgt => by
    have hba : a + 1 ≤ b := hgt
    have hb1 : a ≤ b - 1 := by omega
    have hmul : (a + 1) * a ≤ b * (b - 1) := Nat.mul_le_mul hba hb1
    have hbb : b * (b - 1) + b = b * b := by
      calc b * (b - 1) + b
          = b * (b - 1) + b * 1 := by rw [Nat.mul_one]
        _ = b * (b - 1 + 1) := by rw [← Nat.mul_add]
        _ = b * b := by congr 1; omega
    have haa : (a + 1) * a = a * a + a := by rw [Nat.add_mul, Nat.one_mul]
    rw [haa] at hmul
    omega)

theorem hereditary_hole_free_domination_bound (n : Nat) :
    ∀ (xs : List G), xs.length ≤ n →
      (∀ ys, SubDiff xs ys AbGroup2TF.zero → 0 < signed ys AbGroup2TF.zero) →
      ∀ s : G, signed xs s ≤ signed xs AbGroup2TF.zero := by
  induction n with
  | zero =>
      intro xs hlen _ s
      cases xs with
      | nil =>
          simp only [signed]
          by_cases hs : s = AbGroup2TF.zero <;> simp [hs]
      | cons _ _ => simp at hlen
  | succ n ih =>
      intro xs hlen hnohole s
      have hA_pos : 0 < signed xs AbGroup2TF.zero := hnohole xs (SubDiff.refl xs)
      have hdiag_s : signed xs s * signed xs s =
          signed xs s + recombStrict xs AbGroup2TF.zero (fun ys => signed ys s) := by
        have hs0 := recomb_signed_eq xs AbGroup2TF.zero s
        rw [AbGroup2TF.add_zero] at hs0
        have hsub0 : AbGroup2TF.sub s AbGroup2TF.zero = s := by
          unfold AbGroup2TF.sub; rw [AbGroup2TF.neg_zero, AbGroup2TF.add_zero]
        rw [hsub0, recomb_split_zero] at hs0
        exact hs0.symm
      have hdiag_0 : signed xs AbGroup2TF.zero * signed xs AbGroup2TF.zero =
          signed xs AbGroup2TF.zero +
            recombStrict xs AbGroup2TF.zero (fun ys => signed ys AbGroup2TF.zero) := by
        have hs0 := recomb_signed_eq xs AbGroup2TF.zero AbGroup2TF.zero
        rw [AbGroup2TF.add_zero] at hs0
        have hsub0 : AbGroup2TF.sub AbGroup2TF.zero (AbGroup2TF.zero : G) = AbGroup2TF.zero := by
          unfold AbGroup2TF.sub; rw [AbGroup2TF.neg_zero, AbGroup2TF.add_zero]
        rw [hsub0, recomb_split_zero] at hs0
        exact hs0.symm
      have hstrict :
          recombStrict xs AbGroup2TF.zero (fun ys => signed ys s) ≤
          recombStrict xs AbGroup2TF.zero (fun ys => signed ys AbGroup2TF.zero) := by
        apply recombStrict_le_of_pointwise
        intro ys hy hlt
        have hylen : ys.length ≤ n := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hlen)
        exact ih ys hylen (fun zs hz => hnohole zs (SubDiff.zero_trans hy hz)) s
      apply sq_sub_le_sq_sub hA_pos
      omega

/-- **Théorème 1 (Dominance sans trou central héréditaire)** :
si aucun résidu pair atteignable `ys` de `xs` n'est un trou central (`0 < signed ys 0`),
alors `signed xs s ≤ signed xs 0` pour toute cible `s`. -/
theorem hereditary_hole_free_domination (xs : List G)
    (hnohole : ∀ ys, SubDiff xs ys AbGroup2TF.zero → 0 < signed ys AbGroup2TF.zero)
    (s : G) :
    signed xs s ≤ signed xs AbGroup2TF.zero :=
  hereditary_hole_free_domination_bound xs.length xs (Nat.le_refl _) hnohole s

end Core

/-! ## Témoin explicite `A_H6` en dimension 4 sans aucun plan tordu (zéro 4-cycle) -/

@[ext]
structure V4 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  x4 : Int
  deriving DecidableEq

instance : AbGroup2TF V4 where
  zero := ⟨0, 0, 0, 0, 0⟩
  add a b := ⟨a.x0 + b.x0, a.x1 + b.x1, a.x2 + b.x2, a.x3 + b.x3, a.x4 + b.x4⟩
  neg a := ⟨-a.x0, -a.x1, -a.x2, -a.x3, -a.x4⟩
  add_assoc := by intro a b c; apply V4.ext <;> dsimp <;> omega
  add_comm := by intro a b; apply V4.ext <;> dsimp <;> omega
  zero_add := by intro a; apply V4.ext <;> dsimp <;> omega
  add_neg_cancel := by intro a; apply V4.ext <;> dsimp <;> omega
  two_torsion_free := by
    intro a ha
    have h0 := congrArg V4.x0 ha
    have h1 := congrArg V4.x1 ha
    have h2 := congrArg V4.x2 ha
    have h3 := congrArg V4.x3 ha
    have h4 := congrArg V4.x4 ha
    dsimp at h0 h1 h2 h3 h4
    apply V4.ext <;> dsimp <;> omega

def c0000 : V4 := ⟨0, 0, 0, 0, 1⟩
def c1111 : V4 := ⟨1, 1, 1, 1, 1⟩
def c0111 : V4 := ⟨0, 1, 1, 1, 1⟩
def c1011 : V4 := ⟨1, 0, 1, 1, 1⟩
def c1101 : V4 := ⟨1, 1, 0, 1, 1⟩
def c1110 : V4 := ⟨1, 1, 1, 0, 1⟩

/-- Noyau de Hadamard-3 à 6 sommets dans {0,1}⁴. -/
def H6 : List V4 := [c0000, c1111, c0111, c1011, c1101, c1110]

/-- Contre-exemple minimal à CF₄ sans aucun plan tordu (8 colonnes dans {0,1}⁴). -/
def A_H6 : List V4 := [c0000, c1111, c0111, c1011, c1101, c1110, c1111, c1111]

theorem H6_is_central_hole : signed H6 ⟨0, 0, 0, 0, 0⟩ = 0 := by decide

theorem A_H6_central_value : signed A_H6 ⟨0, 0, 0, 0, 0⟩ = 2 := by decide

theorem A_H6_rival_value : signed A_H6 ⟨0, 0, 2, 2, 0⟩ = 3 := by decide

theorem A_H6_fails_CF4 : signed A_H6 ⟨0, 0, 0, 0, 0⟩ < signed A_H6 ⟨0, 0, 2, 2, 0⟩ := by decide

/-- Vérifie l'absence totale de 4-cycle binaire (mod 2) dans `H6`, donc zéro plan tordu. -/
def has4Cycle (xs : List V4) : Bool :=
  let rec go : List V4 → Nat → Int → Int → Int → Int → Bool
    | _, 4, s0, s1, s2, s3 => (s0 % 2 == 0) && (s1 % 2 == 0) && (s2 % 2 == 0) && (s3 % 2 == 0)
    | [], _, _, _, _, _ => false
    | a :: rest, k, s0, s1, s2, s3 =>
        go rest (k + 1) (s0 + a.x0) (s1 + a.x1) (s2 + a.x2) (s3 + a.x3) ||
        go rest k s0 s1 s2 s3
  go xs 0 0 0 0 0

theorem H6_no_4cycle : has4Cycle H6 = false := by decide

#print axioms recomb_signed_eq
#print axioms hereditary_hole_free_domination
#print axioms H6_is_central_hole
#print axioms A_H6_fails_CF4
#print axioms H6_no_4cycle

end CFNHoleFree
