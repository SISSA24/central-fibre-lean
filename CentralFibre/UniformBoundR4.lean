/-!
# CF-N — Cycle 1, entrée 2 (Gemini) :
Contre-audit formel de la borne uniforme `R₄(n) ≤ C₄` (ChatGPT) et famille infinie `R₄(10+2m) ≥ 6`.

Fichier autonome Lean 4.28.0 (sans Mathlib, sans `sorry`, `admit`, `native_decide` ni axiome nouveau).

Contenu :
1. Convolution exacte `conv`, symétrie `signed_neg`, borne `conv_le_of_bound` et minoration `signed_mul_le_conv`.
2. Lemme d'autocorrélation `signed_double_le_zero` (étape (c) de ChatGPT) en toute généralité sur `AbGroup2TF`.
3. Inégalité maîtresse `chatgpt_core_bound` (étape (d) de ChatGPT) sur tout `alpha, beta : List G`.
4. Famille infinie explicite `W6_family m := replicate (2*m) p9 ++ W6_n10` en dimension 4 vérifiant pour tout `m : Nat` :
   `0 < signed (W6_family m) 0` et `signed (W6_family m) s_star = 6 * signed (W6_family m) 0`, d'où `R₄(10 + 2m) ≥ 6`.
-/

namespace CFNUniformR4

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

theorem neg_add_cancel {G : Type} [AbGroup2TF G] (a : G) :
    AbGroup2TF.add (AbGroup2TF.neg a) a = AbGroup2TF.zero := by
  rw [AbGroup2TF.add_comm, AbGroup2TF.add_neg_cancel]

theorem neg_zero {G : Type} [AbGroup2TF G] :
    AbGroup2TF.neg (G := G) AbGroup2TF.zero = AbGroup2TF.zero := by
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

theorem neg_sub {G : Type} [AbGroup2TF G] (a b : G) :
    AbGroup2TF.neg (sub a b) = AbGroup2TF.add (AbGroup2TF.neg a) b := by
  unfold sub; rw [neg_add, neg_neg]

theorem sub_zero {G : Type} [AbGroup2TF G] (a : G) : sub a AbGroup2TF.zero = a := by
  unfold sub; rw [neg_zero, add_zero]

theorem zero_sub {G : Type} [AbGroup2TF G] (a : G) : sub AbGroup2TF.zero a = AbGroup2TF.neg a := by
  unfold sub; rw [AbGroup2TF.zero_add]

theorem sub_sub_self {G : Type} [AbGroup2TF G] (s u : G) : sub s (sub s u) = u := by
  unfold sub
  rw [neg_add, neg_neg, ← AbGroup2TF.add_assoc, AbGroup2TF.add_neg_cancel, AbGroup2TF.zero_add]

theorem add_right_comm {G : Type} [AbGroup2TF G] (a b c : G) :
    AbGroup2TF.add (AbGroup2TF.add a b) c = AbGroup2TF.add (AbGroup2TF.add a c) b := by
  rw [AbGroup2TF.add_assoc, AbGroup2TF.add_comm b c, ← AbGroup2TF.add_assoc]

theorem sub_add_right_swap {G : Type} [AbGroup2TF G] (s a v : G) :
    sub s (sub v a) = sub (AbGroup2TF.add s a) v := by
  unfold sub
  rw [neg_add, neg_neg, AbGroup2TF.add_assoc, AbGroup2TF.add_comm (AbGroup2TF.neg v) a,
      ← AbGroup2TF.add_assoc]

theorem sub_add_left_swap {G : Type} [AbGroup2TF G] (s a v : G) :
    sub s (AbGroup2TF.add v a) = sub (sub s a) v := by
  unfold sub
  rw [neg_add, AbGroup2TF.add_assoc, AbGroup2TF.add_comm (AbGroup2TF.neg v) (AbGroup2TF.neg a),
      ← AbGroup2TF.add_assoc]

theorem sub_add_cancel {G : Type} [AbGroup2TF G] (v a : G) :
    sub (AbGroup2TF.add v a) a = v := by
  unfold sub; rw [AbGroup2TF.add_assoc, AbGroup2TF.add_neg_cancel, add_zero]

theorem add_sub_cancel {G : Type} [AbGroup2TF G] (v a : G) :
    AbGroup2TF.add (sub v a) a = v := by
  unfold sub; rw [AbGroup2TF.add_assoc, neg_add_cancel, add_zero]

theorem neg_eq_neg_iff {G : Type} [AbGroup2TF G] (a b : G) :
    AbGroup2TF.neg a = AbGroup2TF.neg b ↔ a = b := by
  constructor
  · intro h; have := congrArg AbGroup2TF.neg h; rwa [neg_neg, neg_neg] at this
  · intro h; rw [h]

end AbGroup2TF

section ConvAndBounds

variable {G : Type} [AbGroup2TF G] [DecidableEq G]

def signed : List G → G → Nat
  | [], s => if s = AbGroup2TF.zero then 1 else 0
  | a :: xs, s => signed xs (AbGroup2TF.sub s a) + signed xs (AbGroup2TF.add s a)

def conv : List G → (G → Nat) → G → Nat
  | [], g, s => g s
  | a :: xs, g, s => conv xs g (AbGroup2TF.sub s a) + conv xs g (AbGroup2TF.add s a)

theorem signed_neg (xs : List G) (s : G) :
    signed xs (AbGroup2TF.neg s) = signed xs s := by
  induction xs generalizing s with
  | nil =>
      simp only [signed]
      have h0 : AbGroup2TF.neg s = AbGroup2TF.zero ↔ s = AbGroup2TF.zero := by
        constructor
        · intro h
          have := congrArg AbGroup2TF.neg h
          rwa [AbGroup2TF.neg_neg, AbGroup2TF.neg_zero] at this
        · intro h; rw [h, AbGroup2TF.neg_zero]
      by_cases hs : s = AbGroup2TF.zero
      · have hn : AbGroup2TF.neg s = AbGroup2TF.zero := h0.2 hs
        rw [if_pos hs, if_pos hn]
      · have hn : AbGroup2TF.neg s ≠ AbGroup2TF.zero := fun h => hs (h0.1 h)
        rw [if_neg hs, if_neg hn]
  | cons a xs ih =>
      simp only [signed]
      have h1 : AbGroup2TF.sub (AbGroup2TF.neg s) a = AbGroup2TF.neg (AbGroup2TF.add s a) := by
        unfold AbGroup2TF.sub; rw [AbGroup2TF.neg_add]
      have h2 : AbGroup2TF.add (AbGroup2TF.neg s) a = AbGroup2TF.neg (AbGroup2TF.sub s a) := by
        rw [AbGroup2TF.neg_sub]
      rw [h1, h2, ih (AbGroup2TF.add s a), ih (AbGroup2TF.sub s a), Nat.add_comm]

theorem signed_append_eq_conv (xs ys : List G) (s : G) :
    signed (xs ++ ys) s = conv xs (signed ys) s := by
  induction xs generalizing s with
  | nil => simp [conv]
  | cons a xs ih =>
      simp only [List.cons_append, signed, conv]
      rw [ih (AbGroup2TF.sub s a), ih (AbGroup2TF.add s a)]

omit [DecidableEq G] in
theorem conv_le_of_bound (xs : List G) (g : G → Nat) (M : Nat) (hM : ∀ u, g u ≤ M) (s : G) :
    conv xs g s ≤ 2 ^ xs.length * M := by
  induction xs generalizing s with
  | nil => simp [conv, hM s]
  | cons a xs ih =>
      simp only [conv, List.length_cons, Nat.pow_succ, Nat.mul_comm _ 2, Nat.two_mul, Nat.add_mul]
      have h1 := ih (AbGroup2TF.sub s a)
      have h2 := ih (AbGroup2TF.add s a)
      omega

omit [DecidableEq G] in
theorem conv_mono (xs : List G) (g₁ g₂ : G → Nat) (h : ∀ u, g₁ u ≤ g₂ u) (s : G) :
    conv xs g₁ s ≤ conv xs g₂ s := by
  induction xs generalizing s with
  | nil => exact h s
  | cons a xs ih =>
      simp only [conv]
      exact Nat.add_le_add (ih _) (ih _)

omit [DecidableEq G] in
theorem conv_mul_const (xs : List G) (g : G → Nat) (c : Nat) (s : G) :
    conv xs (fun u => g u * c) s = conv xs g s * c := by
  induction xs generalizing s with
  | nil => simp [conv]
  | cons a xs ih =>
      simp only [conv]
      rw [ih (AbGroup2TF.sub s a), ih (AbGroup2TF.add s a), Nat.add_mul]

theorem signed_mul_le_conv (xs : List G) (g : G → Nat) (s : G) :
    signed xs s * g AbGroup2TF.zero ≤ conv xs g s := by
  have h1 : ∀ u, (if u = AbGroup2TF.zero then 1 else 0) * g AbGroup2TF.zero ≤ g u := by
    intro u
    by_cases hu : u = AbGroup2TF.zero
    · subst hu; simp
    · simp [hu]
  have hm := conv_mono xs (fun u => (if u = AbGroup2TF.zero then 1 else 0) * g AbGroup2TF.zero) g h1 s
  rw [conv_mul_const] at hm
  have hnil : conv xs (fun u => if u = AbGroup2TF.zero then 1 else 0) s = signed xs s := by
    have ha := signed_append_eq_conv xs [] s
    simpa [List.append_nil, signed] using ha.symm
  rwa [hnil] at hm

/-! ### Lemme d'autocorrélation (étape (c) de ChatGPT) -/

def paths : List G → List G
  | [] => [AbGroup2TF.zero]
  | a :: xs =>
      (paths xs).map (fun v => AbGroup2TF.sub v a) ++
      (paths xs).map (fun v => AbGroup2TF.add v a)

omit [AbGroup2TF G] in
private theorem count_map_bij (xs : List G) (f g : G → G)
    (hl : ∀ v, g (f v) = v) (hr : ∀ u, f (g u) = u) (y : G) :
    (xs.map f).count y = xs.count (g y) := by
  induction xs with
  | nil => simp
  | cons v vs ih =>
      simp only [List.map_cons, List.count_cons, ih]
      congr 1
      by_cases h : f v = y
      · have hv : v = g y := by rw [← h, hl v]
        have hb1 : (f v == y) = true := beq_iff_eq.mpr h
        have hb2 : (v == g y) = true := beq_iff_eq.mpr hv
        simp only [hb1, hb2, ↓reduceIte]
      · have hv : v ≠ g y := fun hv' => h (by rw [hv', hr y])
        have hb1 : (f v == y) = false := beq_false_of_ne h
        have hb2 : (v == g y) = false := beq_false_of_ne hv
        simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte]

theorem signed_eq_count_paths (xs : List G) (s : G) :
    signed xs s = (paths xs).count s := by
  induction xs generalizing s with
  | nil =>
      simp only [signed, paths, List.count_cons, List.count_nil, Nat.zero_add]
      by_cases hs : s = AbGroup2TF.zero
      · subst hs; simp
      · have hne : (AbGroup2TF.zero == s) = false := beq_false_of_ne (Ne.symm hs)
        simp [hs, hne]
  | cons a xs ih =>
      simp only [signed, paths, List.count_append]
      have hsub : ((paths xs).map (fun v => AbGroup2TF.add v a)).count s =
          (paths xs).count (AbGroup2TF.sub s a) :=
        count_map_bij (paths xs) (fun v => AbGroup2TF.add v a) (fun u => AbGroup2TF.sub u a)
          (fun v => AbGroup2TF.sub_add_cancel v a) (fun u => AbGroup2TF.add_sub_cancel u a) s
      have hadd : ((paths xs).map (fun v => AbGroup2TF.sub v a)).count s =
          (paths xs).count (AbGroup2TF.add s a) :=
        count_map_bij (paths xs) (fun v => AbGroup2TF.sub v a) (fun u => AbGroup2TF.add u a)
          (fun v => AbGroup2TF.add_sub_cancel v a) (fun u => AbGroup2TF.sub_add_cancel u a) s
      rw [ih (AbGroup2TF.sub s a), ih (AbGroup2TF.add s a), hsub, hadd, Nat.add_comm]

private theorem list_sum_append (l₁ l₂ : List Nat) : (l₁ ++ l₂).sum = l₁.sum + l₂.sum := by
  induction l₁ with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append, List.sum_cons, ih, Nat.add_assoc]

omit [DecidableEq G] in
theorem conv_eq_sum_paths (xs : List G) (g : G → Nat) (s : G) :
    conv xs g s = ((paths xs).map (fun u => g (AbGroup2TF.sub s u))).sum := by
  induction xs generalizing s with
  | nil => simp [conv, paths, AbGroup2TF.sub_zero]
  | cons a xs ih =>
      simp only [conv, paths, List.map_append, list_sum_append]
      rw [ih (AbGroup2TF.sub s a), ih (AbGroup2TF.add s a)]
      have h1 : (paths xs).map (fun v => g (AbGroup2TF.sub (AbGroup2TF.add s a) v)) =
          ((paths xs).map (fun v => AbGroup2TF.sub v a)).map (fun u => g (AbGroup2TF.sub s u)) := by
        rw [List.map_map]
        congr 1; funext v; dsimp; rw [AbGroup2TF.sub_add_right_swap]
      have h2 : (paths xs).map (fun v => g (AbGroup2TF.sub (AbGroup2TF.sub s a) v)) =
          ((paths xs).map (fun v => AbGroup2TF.add v a)).map (fun u => g (AbGroup2TF.sub s u)) := by
        rw [List.map_map]
        congr 1; funext v; dsimp; rw [AbGroup2TF.sub_add_left_swap]
      rw [← h1, ← h2, Nat.add_comm]

def dedup : List G → List G
  | [] => []
  | x :: xs => if x ∈ xs then dedup xs else x :: dedup xs

omit [AbGroup2TF G] in
theorem mem_dedup (xs : List G) (x : G) : x ∈ dedup xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [dedup]
  | cons y ys ih =>
      simp only [dedup]
      by_cases hy : y ∈ ys
      · simp only [hy, ↓reduceIte, ih, List.mem_cons]
        exact ⟨fun h => Or.inr h, fun h => h.elim (fun he => he ▸ hy) id⟩
      · simp only [hy, ↓reduceIte, List.mem_cons, ih]

omit [AbGroup2TF G] in
theorem nodup_dedup (xs : List G) : (dedup xs).Nodup := by
  induction xs with
  | nil => simp [dedup]
  | cons y ys ih =>
      simp only [dedup]
      by_cases hy : y ∈ ys
      · simpa [hy] using ih
      · simp only [hy, ↓reduceIte, List.nodup_cons]
        exact ⟨fun h => hy ((mem_dedup ys y).1 h), ih⟩

omit [AbGroup2TF G] in
private theorem sum_if_ne_zero (xs : List G) (y : G) (h : G → Nat) (hmem : ∀ u ∈ xs, u ≠ y) :
    (xs.map (fun u => if u = y then h u else 0)).sum = 0 := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hz : z ≠ y := hmem z (by simp)
      have ihv := ih (fun u hu => hmem u (by simp [hu]))
      simp [hz, ihv]

omit [AbGroup2TF G] in
private theorem sum_if_mem (L : List G) (hnd : L.Nodup) (x : G) (hx : x ∈ L) (h : G → Nat) :
    (L.map (fun u => if u = x then h u else 0)).sum = h x := by
  induction L with
  | nil => cases hx
  | cons y ys ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons]
      by_cases hxy : y = x
      · subst hxy
        have hzero := sum_if_ne_zero ys y h (fun u hu he => hnd.1 (he ▸ hu))
        simp [hzero]
      · have hxs : x ∈ ys := by
          rcases List.mem_cons.1 hx with rfl | hmem
          · exact absurd rfl hxy
          · exact hmem
        simp [hxy, ih hnd.2 hxs]

omit [AbGroup2TF G] [DecidableEq G] in
private theorem sum_map_zero (L : List G) : (L.map (fun (_ : G) => (0 : Nat))).sum = 0 := by
  induction L with
  | nil => simp
  | cons _ ys ih => simp [ih]

omit [AbGroup2TF G] in
private theorem sum_count_cons_split (L : List G) (x : G) (P' : List G) (h : G → Nat) :
    (L.map (fun u => (x :: P').count u * h u)).sum =
    (L.map (fun u => P'.count u * h u)).sum + (L.map (fun u => if u = x then h u else 0)).sum := by
  induction L with
  | nil => simp
  | cons u us ihu =>
      simp only [List.map_cons, List.sum_cons]
      rw [ihu]
      have hhead : (x :: P').count u * h u = P'.count u * h u + (if u = x then h u else 0) := by
        simp only [List.count_cons]
        by_cases hux : u = x
        · subst hux; simp only [beq_self_eq_true, ↓reduceIte, Nat.add_mul, Nat.one_mul]
        · have hbf : (x == u) = false := beq_false_of_ne (Ne.symm hux)
          simp only [hux, hbf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [hhead]
      omega

omit [AbGroup2TF G] in
private theorem sum_count_eq_map_sum (P L : List G) (h : G → Nat)
    (hnd : L.Nodup) (hsub : ∀ u ∈ P, u ∈ L) :
    (L.map (fun u => P.count u * h u)).sum = (P.map h).sum := by
  induction P with
  | nil =>
      simpa [List.count_nil, Nat.zero_mul] using sum_map_zero L
  | cons x P' ih =>
      have hP' : ∀ u ∈ P', u ∈ L := fun u hu => hsub u (by simp [hu])
      have hx : x ∈ L := hsub x (by simp)
      simp only [List.map_cons, List.sum_cons]
      rw [← ih hP', sum_count_cons_split, sum_if_mem L hnd x hx h]
      omega

private theorem two_mul_le_sq_sum (a b : Nat) : 2 * (a * b) ≤ a * a + b * b := by
  by_cases h : b ≤ a
  · have hid : a * a + b * b = (a - b) * (a - b) + 2 * (a * b) := by
      have ha : a = (a - b) + b := by omega
      calc a * a + b * b
          = ((a - b) + b) * ((a - b) + b) + b * b := by rw [← ha]
        _ = (a - b) * (a - b) + (a - b) * b + b * (a - b) + b * b + b * b := by
            simp only [Nat.add_mul, Nat.mul_add]; omega
        _ = (a - b) * (a - b) + 2 * (b * ((a - b) + b)) := by
            rw [Nat.mul_comm (a - b) b, Nat.mul_add]; omega
        _ = (a - b) * (a - b) + 2 * (a * b) := by rw [← ha, Nat.mul_comm b a]
    omega
  · have hid : a * a + b * b = (b - a) * (b - a) + 2 * (a * b) := by
      have hb : b = (b - a) + a := by omega
      calc a * a + b * b
          = a * a + ((b - a) + a) * ((b - a) + a) := by rw [← hb]
        _ = (b - a) * (b - a) + (b - a) * a + a * (b - a) + a * a + a * a := by
            simp only [Nat.add_mul, Nat.mul_add]; omega
        _ = (b - a) * (b - a) + 2 * (a * ((b - a) + a)) := by
            rw [Nat.mul_comm (b - a) a, Nat.mul_add]; omega
        _ = (b - a) * (b - a) + 2 * (a * b) := by rw [← hb]
    omega

/-- **Lemme d'autocorrélation (étape (c) de ChatGPT)** :
pour tout `beta : List G` et toute cible `s : G`, `signed (beta ++ beta) s ≤ signed (beta ++ beta) 0`. -/
theorem signed_double_le_zero (beta : List G) (s : G) :
    signed (beta ++ beta) s ≤ signed (beta ++ beta) AbGroup2TF.zero := by
  let P := paths beta
  let P' := P.map (fun v => AbGroup2TF.sub s v)
  let L := dedup (P ++ P')
  have hnd : L.Nodup := nodup_dedup (P ++ P')
  have hsubP : ∀ u ∈ P, u ∈ L := fun u hu => (mem_dedup (P ++ P') u).2 (by simp [hu])
  have hsubP' : ∀ u ∈ P', u ∈ L := fun u hu => (mem_dedup (P ++ P') u).2 (by simp [hu])
  have hs_eq : signed (beta ++ beta) s = (L.map (fun u => P.count u * P.count (AbGroup2TF.sub s u))).sum := by
    rw [signed_append_eq_conv, conv_eq_sum_paths]
    have hcnt : P.map (fun u => signed beta (AbGroup2TF.sub s u)) = P.map (fun u => P.count (AbGroup2TF.sub s u)) := by
      congr 1; funext u; exact signed_eq_count_paths beta (AbGroup2TF.sub s u)
    change (P.map (fun u => signed beta (AbGroup2TF.sub s u))).sum = _
    rw [hcnt]
    exact (sum_count_eq_map_sum P L (fun u => P.count (AbGroup2TF.sub s u)) hnd hsubP).symm
  have h0_eq : signed (beta ++ beta) AbGroup2TF.zero = (L.map (fun u => P.count u * P.count u)).sum := by
    rw [signed_append_eq_conv, conv_eq_sum_paths]
    have hcnt : P.map (fun u => signed beta (AbGroup2TF.sub AbGroup2TF.zero u)) = P.map (fun u => P.count u) := by
      congr 1; funext u
      rw [AbGroup2TF.zero_sub, signed_neg, signed_eq_count_paths]
    change (P.map (fun u => signed beta (AbGroup2TF.sub AbGroup2TF.zero u))).sum = _
    rw [hcnt]
    exact (sum_count_eq_map_sum P L (fun u => P.count u) hnd hsubP).symm
  have hshift_eq : (L.map (fun u => P.count (AbGroup2TF.sub s u) * P.count (AbGroup2TF.sub s u))).sum =
      (L.map (fun u => P.count u * P.count u)).sum := by
    have hP'_count : ∀ u : G, P'.count u = P.count (AbGroup2TF.sub s u) :=
      count_map_bij P (fun v => AbGroup2TF.sub s v) (fun u => AbGroup2TF.sub s u)
        (fun v => AbGroup2TF.sub_sub_self s v) (fun u => AbGroup2TF.sub_sub_self s u)
    have hsum1 : (L.map (fun u => P.count (AbGroup2TF.sub s u) * P.count (AbGroup2TF.sub s u))).sum =
        (P'.map (fun u => P.count (AbGroup2TF.sub s u))).sum := by
      have hm : L.map (fun u => P.count (AbGroup2TF.sub s u) * P.count (AbGroup2TF.sub s u)) =
          L.map (fun u => P'.count u * P.count (AbGroup2TF.sub s u)) := by
        congr 1; funext u; rw [hP'_count u]
      rw [hm]
      exact sum_count_eq_map_sum P' L (fun u => P.count (AbGroup2TF.sub s u)) hnd hsubP'
    have hsum2 : (P'.map (fun u => P.count (AbGroup2TF.sub s u))).sum = (P.map (fun v => P.count v)).sum := by
      change (List.map (fun u => P.count (AbGroup2TF.sub s u)) (P.map (fun v => AbGroup2TF.sub s v))).sum = _
      rw [List.map_map]
      congr 2; funext v; dsimp; rw [AbGroup2TF.sub_sub_self]
    rw [hsum1, hsum2]
    exact (sum_count_eq_map_sum P L (fun u => P.count u) hnd hsubP).symm
  have hpoint : 2 * (L.map (fun u => P.count u * P.count (AbGroup2TF.sub s u))).sum ≤
      (L.map (fun u => P.count u * P.count u)).sum +
      (L.map (fun u => P.count (AbGroup2TF.sub s u) * P.count (AbGroup2TF.sub s u))).sum := by
    clear hs_eq h0_eq hshift_eq hnd hsubP hsubP'
    induction L with
    | nil => simp
    | cons u us ihu =>
        simp only [List.map_cons, List.sum_cons]
        have hl := two_mul_le_sq_sum (P.count u) (P.count (AbGroup2TF.sub s u))
        omega
  rw [hs_eq, h0_eq]
  rw [hshift_eq] at hpoint
  omega

/-- **Inégalité maîtresse de ChatGPT (étape (d))** :
pour tous `alpha, beta : List G` et toute cible `s : G`,
`signed (alpha ++ (beta ++ beta)) s * signed alpha 0 ≤ 2^alpha.length * signed (alpha ++ (beta ++ beta)) 0`. -/
theorem chatgpt_core_bound (alpha beta : List G) (s : G) :
    signed (alpha ++ (beta ++ beta)) s * signed alpha AbGroup2TF.zero ≤
      2 ^ alpha.length * signed (alpha ++ (beta ++ beta)) AbGroup2TF.zero := by
  have hub : signed (alpha ++ (beta ++ beta)) s ≤ 2 ^ alpha.length * signed (beta ++ beta) AbGroup2TF.zero := by
    rw [signed_append_eq_conv]
    exact conv_le_of_bound alpha (signed (beta ++ beta)) (signed (beta ++ beta) AbGroup2TF.zero)
      (signed_double_le_zero beta) s
  have hlb : signed alpha AbGroup2TF.zero * signed (beta ++ beta) AbGroup2TF.zero ≤
      signed (alpha ++ (beta ++ beta)) AbGroup2TF.zero := by
    have hs := signed_mul_le_conv alpha (signed (beta ++ beta)) AbGroup2TF.zero
    rwa [← signed_append_eq_conv] at hs
  have h1 : signed (alpha ++ (beta ++ beta)) s * signed alpha AbGroup2TF.zero ≤
      (2 ^ alpha.length * signed (beta ++ beta) AbGroup2TF.zero) * signed alpha AbGroup2TF.zero :=
    Nat.mul_le_mul_right _ hub
  have h2 : (2 ^ alpha.length * signed (beta ++ beta) AbGroup2TF.zero) * signed alpha AbGroup2TF.zero =
      2 ^ alpha.length * (signed alpha AbGroup2TF.zero * signed (beta ++ beta) AbGroup2TF.zero) := by
    rw [Nat.mul_assoc, Nat.mul_comm (signed (beta ++ beta) AbGroup2TF.zero)]
  have h3 : 2 ^ alpha.length * (signed alpha AbGroup2TF.zero * signed (beta ++ beta) AbGroup2TF.zero) ≤
      2 ^ alpha.length * signed (alpha ++ (beta ++ beta)) AbGroup2TF.zero :=
    Nat.mul_le_mul_left _ hlb
  exact Nat.le_trans h1 (h2 ▸ h3)

end ConvAndBounds

/-! ## Famille infinie exacte en dimension 4 : R₄(10 + 2m) ≥ 6 pour tout m ∈ ℕ -/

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

def smulV4 (k : Int) (v : V4) : V4 :=
  ⟨k * v.x0, k * v.x1, k * v.x2, k * v.x3, k * v.x4⟩

def v0000 : V4 := ⟨0, 0, 0, 0, 1⟩
def v1001 : V4 := ⟨1, 0, 0, 1, 1⟩
def v0101 : V4 := ⟨0, 1, 0, 1, 1⟩
def v0011 : V4 := ⟨0, 0, 1, 1, 1⟩
def v1110 : V4 := ⟨1, 1, 1, 0, 1⟩
def v1111 : V4 := ⟨1, 1, 1, 1, 1⟩

/-- Cœur minimal de taille 10 (orbite 1 de ratio 6). -/
def W6_n10 : List V4 :=
  [v1001, v0101, v0011, v1111, v0000, v0000, v1110, v1110, v1111, v1111]

/-- Profil scalant p₉ = (1, 0, 0, 1, 1) répliqué `2m` fois. -/
def p9 : V4 := v1001

/-- Cible rivale s* = (0, 0, 2, 0, 0) donnant F(s*) = 6 · F(0). -/
def s_star : V4 := ⟨0, 0, 2, 0, 0⟩

def W6_family (m : Nat) : List V4 := List.replicate (2 * m) p9 ++ W6_n10

def G0 (m : Nat) (k : Int) : Nat := signed (W6_family m) (smulV4 (2 * k) p9)
def Gs (m : Nat) (k : Int) : Nat := signed (W6_family m) (AbGroup2TF.add s_star (smulV4 (2 * k) p9))

/-- Fonctionnelle linéaire L(v) = 2*v.x0 - v.x1 - v.x2, de norme L¹ égale à 4 sur W6_n10. -/
def linL (v : V4) : Int := 2 * v.x0 - v.x1 - v.x2

def absInt (x : Int) : Int := if 0 ≤ x then x else -x

def l1Sum : List V4 → Int
  | [] => 0
  | a :: xs => absInt (linL a) + l1Sum xs

theorem signed_linL_bound (xs : List V4) (u : V4) :
    0 < signed xs u → -(l1Sum xs) ≤ linL u ∧ linL u ≤ l1Sum xs := by
  induction xs generalizing u with
  | nil =>
      intro hpos
      simp only [signed] at hpos
      by_cases hu : u = AbGroup2TF.zero
      · subst hu; change (0 : Int) ≤ 0 ∧ (0 : Int) ≤ 0; omega
      · simp [hu] at hpos
  | cons a xs ih =>
      intro hpos
      simp only [signed] at hpos
      have hsum : 0 < signed xs (AbGroup2TF.sub u a) ∨ 0 < signed xs (AbGroup2TF.add u a) := by omega
      have hls : linL (AbGroup2TF.sub u a) = linL u - linL a := by
        change 2 * (u.x0 + -a.x0) - (u.x1 + -a.x1) - (u.x2 + -a.x2) =
          (2 * u.x0 - u.x1 - u.x2) - (2 * a.x0 - a.x1 - a.x2)
        omega
      have hla : linL (AbGroup2TF.add u a) = linL u + linL a := by
        change 2 * (u.x0 + a.x0) - (u.x1 + a.x1) - (u.x2 + a.x2) =
          (2 * u.x0 - u.x1 - u.x2) + (2 * a.x0 - a.x1 - a.x2)
        omega
      change -(absInt (linL a) + l1Sum xs) ≤ linL u ∧ linL u ≤ absInt (linL a) + l1Sum xs
      rcases hsum with hl | hr
      · have hb := ih (AbGroup2TF.sub u a) hl
        rw [hls] at hb
        unfold absInt; split <;> omega
      · have hb := ih (AbGroup2TF.add u a) hr
        rw [hla] at hb
        unfold absInt; split <;> omega

private theorem G0_zero_gt1 (k : Int) (hk : k < -1 ∨ 1 < k) : G0 0 k = 0 := by
  by_cases h : G0 0 k = 0
  · exact h
  · exfalso
    have hpos : 0 < signed W6_n10 (smulV4 (2 * k) p9) := by
      have hne : signed W6_n10 (smulV4 (2 * k) p9) ≠ 0 := by
        simpa [G0, W6_family] using h
      exact Nat.pos_of_ne_zero hne
    have hb := signed_linL_bound W6_n10 (smulV4 (2 * k) p9) hpos
    have hl1 : l1Sum W6_n10 = 4 := by decide
    have hlu : linL (smulV4 (2 * k) p9) = 4 * k := by
      simp [linL, smulV4, p9, v1001]; omega
    rw [hl1, hlu] at hb
    omega

private theorem Gs_zero_not01 (k : Int) (hk : k < 0 ∨ 1 < k) : Gs 0 k = 0 := by
  by_cases h : Gs 0 k = 0
  · exact h
  · exfalso
    have hpos : 0 < signed W6_n10 (AbGroup2TF.add s_star (smulV4 (2 * k) p9)) := by
      have hne : signed W6_n10 (AbGroup2TF.add s_star (smulV4 (2 * k) p9)) ≠ 0 := by
        simpa [Gs, W6_family] using h
      exact Nat.pos_of_ne_zero hne
    have hb := signed_linL_bound W6_n10 (AbGroup2TF.add s_star (smulV4 (2 * k) p9)) hpos
    have hl1 : l1Sum W6_n10 = 4 := by decide
    have hlu : linL (AbGroup2TF.add s_star (smulV4 (2 * k) p9)) = 4 * k - 2 := by
      simp [linL, AbGroup2TF.add, s_star, smulV4, p9, v1001]; omega
    rw [hl1, hlu] at hb
    omega

private theorem G0_0_m1 : G0 0 (-1) = 1 := by unfold G0 W6_family; decide
private theorem G0_0_0  : G0 0 0 = 2 := by unfold G0 W6_family; decide
private theorem G0_0_1  : G0 0 1 = 1 := by unfold G0 W6_family; decide
private theorem Gs_0_0  : Gs 0 0 = 12 := by unfold Gs W6_family; decide
private theorem Gs_0_1  : Gs 0 1 = 12 := by unfold Gs W6_family; decide

private theorem G0_0_rel (k : Int) : 12 * G0 0 k = Gs 0 k + Gs 0 (k + 1) := by
  by_cases hm1 : k = -1
  · subst hm1
    have h0' : (-1 : Int) + 1 = 0 := by omega
    rw [h0', G0_0_m1, Gs_zero_not01 (-1) (Or.inl (by omega)), Gs_0_0]
  · by_cases h0 : k = 0
    · subst h0
      have h1' : (0 : Int) + 1 = 1 := by omega
      rw [h1', G0_0_0, Gs_0_0, Gs_0_1]
    · by_cases h1 : k = 1
      · subst h1
        have h2' : (1 : Int) + 1 = 2 := by omega
        rw [h2', G0_0_1, Gs_0_1, Gs_zero_not01 2 (Or.inr (by omega))]
      · have hk1 : k < -1 ∨ 1 < k := by omega
        have hk2 : k < 0 ∨ 1 < k := by omega
        have hk3 : k + 1 < 0 ∨ 1 < k + 1 := by omega
        rw [G0_zero_gt1 k hk1, Gs_zero_not01 k hk2, Gs_zero_not01 (k + 1) hk3]

private theorem Gs_0_sym (k : Int) : Gs 0 (1 - k) = Gs 0 k := by
  by_cases h0 : k = 0
  · subst h0; rw [show (1 - 0 : Int) = 1 by omega, Gs_0_1, Gs_0_0]
  · by_cases h1 : k = 1
    · subst h1; rw [show (1 - 1 : Int) = 0 by omega, Gs_0_0, Gs_0_1]
    · have hk1 : k < 0 ∨ 1 < k := by omega
      have hk2 : 1 - k < 0 ∨ 1 < 1 - k := by omega
      rw [Gs_zero_not01 (1 - k) hk2, Gs_zero_not01 k hk1]

private theorem smul_add_two (k : Int) (p : V4) :
    AbGroup2TF.add (smulV4 (2 * k) p) (AbGroup2TF.add p p) = smulV4 (2 * (k + 1)) p := by
  apply V4.ext <;> dsimp [AbGroup2TF.add, smulV4] <;>
    simp only [Int.mul_add, Int.add_mul, Int.mul_one] <;> omega

private theorem smul_sub_two (k : Int) (p : V4) :
    AbGroup2TF.sub (smulV4 (2 * k) p) (AbGroup2TF.add p p) = smulV4 (2 * (k - 1)) p := by
  apply V4.ext <;> dsimp [AbGroup2TF.sub, AbGroup2TF.add, AbGroup2TF.neg, smulV4] <;>
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_one] <;> omega

private theorem G0_step (m : Nat) (k : Int) :
    G0 (m + 1) k = G0 m (k - 1) + 2 * G0 m k + G0 m (k + 1) := by
  have hrep : W6_family (m + 1) = p9 :: p9 :: W6_family m := by
    simp only [W6_family, Nat.mul_add, Nat.mul_one, List.replicate_succ, List.cons_append]
  have hsub1 : ∀ u : V4, AbGroup2TF.sub (AbGroup2TF.sub u p9) p9 =
      AbGroup2TF.sub u (AbGroup2TF.add p9 p9) := by
    intro u; apply V4.ext <;> dsimp [AbGroup2TF.sub, AbGroup2TF.add, AbGroup2TF.neg] <;> omega
  have hmix1 : ∀ u : V4, AbGroup2TF.add (AbGroup2TF.sub u p9) p9 = u := by
    intro u; apply V4.ext <;> dsimp [AbGroup2TF.sub, AbGroup2TF.add, AbGroup2TF.neg] <;> omega
  have hmix2 : ∀ u : V4, AbGroup2TF.sub (AbGroup2TF.add u p9) p9 = u := by
    intro u; apply V4.ext <;> dsimp [AbGroup2TF.sub, AbGroup2TF.add, AbGroup2TF.neg] <;> omega
  have hadd1 : ∀ u : V4, AbGroup2TF.add (AbGroup2TF.add u p9) p9 =
      AbGroup2TF.add u (AbGroup2TF.add p9 p9) := by
    intro u; apply V4.ext <;> dsimp [AbGroup2TF.add] <;> omega
  unfold G0
  rw [hrep]
  simp only [signed, hsub1, hmix1, hmix2, hadd1]
  rw [smul_sub_two k p9, smul_add_two k p9]
  omega

private theorem Gs_step (m : Nat) (k : Int) :
    Gs (m + 1) k = Gs m (k - 1) + 2 * Gs m k + Gs m (k + 1) := by
  have hrep : W6_family (m + 1) = p9 :: p9 :: W6_family m := by
    simp only [W6_family, Nat.mul_add, Nat.mul_one, List.replicate_succ, List.cons_append]
  have hsub1 : ∀ u : V4, AbGroup2TF.sub (AbGroup2TF.sub u p9) p9 =
      AbGroup2TF.sub u (AbGroup2TF.add p9 p9) := by
    intro u; apply V4.ext <;> dsimp [AbGroup2TF.sub, AbGroup2TF.add, AbGroup2TF.neg] <;> omega
  have hmix1 : ∀ u : V4, AbGroup2TF.add (AbGroup2TF.sub u p9) p9 = u := by
    intro u; apply V4.ext <;> dsimp [AbGroup2TF.sub, AbGroup2TF.add, AbGroup2TF.neg] <;> omega
  have hmix2 : ∀ u : V4, AbGroup2TF.sub (AbGroup2TF.add u p9) p9 = u := by
    intro u; apply V4.ext <;> dsimp [AbGroup2TF.sub, AbGroup2TF.add, AbGroup2TF.neg] <;> omega
  have hadd1 : ∀ u : V4, AbGroup2TF.add (AbGroup2TF.add u p9) p9 =
      AbGroup2TF.add u (AbGroup2TF.add p9 p9) := by
    intro u; apply V4.ext <;> dsimp [AbGroup2TF.add] <;> omega
  have hs_sub : AbGroup2TF.sub (AbGroup2TF.add s_star (smulV4 (2 * k) p9)) (AbGroup2TF.add p9 p9) =
      AbGroup2TF.add s_star (smulV4 (2 * (k - 1)) p9) := by
    apply V4.ext <;> dsimp [AbGroup2TF.sub, AbGroup2TF.add, AbGroup2TF.neg, smulV4] <;>
      simp only [Int.mul_sub, Int.sub_mul, Int.mul_one] <;> omega
  have hs_add : AbGroup2TF.add (AbGroup2TF.add s_star (smulV4 (2 * k) p9)) (AbGroup2TF.add p9 p9) =
      AbGroup2TF.add s_star (smulV4 (2 * (k + 1)) p9) := by
    apply V4.ext <;> dsimp [AbGroup2TF.add, smulV4] <;>
      simp only [Int.mul_add, Int.add_mul, Int.mul_one] <;> omega
  unfold Gs
  rw [hrep]
  simp only [signed, hsub1, hmix1, hmix2, hadd1]
  rw [hs_sub, hs_add]
  omega

private theorem G0_rel_all (m : Nat) : ∀ k : Int, 12 * G0 m k = Gs m k + Gs m (k + 1) := by
  induction m with
  | zero => exact G0_0_rel
  | succ m ih =>
      intro k
      rw [G0_step m k, Gs_step m k, Gs_step m (k + 1)]
      have h1 := ih (k - 1)
      have h2 := ih k
      have h3 := ih (k + 1)
      have hkm : (k - 1) + 1 = k := by omega
      have hkp : (k + 1) - 1 = k := by omega
      rw [hkm] at h1
      rw [hkp]
      omega

private theorem Gs_sym_all (m : Nat) : ∀ k : Int, Gs m (1 - k) = Gs m k := by
  induction m with
  | zero => exact Gs_0_sym
  | succ m ih =>
      intro k
      rw [Gs_step m (1 - k), Gs_step m k]
      have h1 : 1 - (k + 1) = 1 - k - 1 := by omega
      have h2 : 1 - (k - 1) = 1 - k + 1 := by omega
      have e1 := ih (k + 1)
      have e2 := ih k
      have e3 := ih (k - 1)
      rw [h1] at e1
      rw [h2] at e3
      omega

private theorem G0_zero_pos (m : Nat) : 0 < G0 m 0 := by
  induction m with
  | zero => rw [G0_0_0]; omega
  | succ m ih =>
      rw [G0_step m 0]
      omega

/-- **Famille infinie exacte R₄(10 + 2m) ≥ 6** :
pour tout `m : Nat`, la famille `W6_family m` de taille `10 + 2m` sur `{0,1}⁴`
a une fibre centrale non nulle et une fibre cible `s_star` valant exactement `6` fois la fibre centrale. -/
theorem W6_family_ratio_6 (m : Nat) :
    (W6_family m).length = 10 + 2 * m ∧
    0 < signed (W6_family m) AbGroup2TF.zero ∧
    signed (W6_family m) s_star = 6 * signed (W6_family m) AbGroup2TF.zero := by
  have hlen : (W6_family m).length = 10 + 2 * m := by
    have hl : W6_n10.length = 10 := by decide
    simp only [W6_family, List.length_append, List.length_replicate, hl]
    omega
  have hz : smulV4 (2 * 0) p9 = AbGroup2TF.zero := by
    apply V4.ext <;> dsimp [smulV4, AbGroup2TF.zero] <;> omega
  have hs0 : AbGroup2TF.add s_star (smulV4 (2 * 0) p9) = s_star := by
    rw [hz, AbGroup2TF.add_zero]
  have hpos : 0 < signed (W6_family m) AbGroup2TF.zero := by
    have hg := G0_zero_pos m
    unfold G0 at hg
    rwa [hz] at hg
  have hrel : 12 * G0 m 0 = Gs m 0 + Gs m 1 := G0_rel_all m 0
  have hsym : Gs m 1 = Gs m 0 := by
    have h := Gs_sym_all m 0
    simpa using h
  rw [hsym] at hrel
  have hrat : Gs m 0 = 6 * G0 m 0 := by omega
  unfold Gs G0 at hrat
  rw [hs0, hz] at hrat
  exact ⟨hlen, hpos, hrat⟩

#print axioms signed_double_le_zero
#print axioms chatgpt_core_bound
#print axioms W6_family_ratio_6

end CFNUniformR4
