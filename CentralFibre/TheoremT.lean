import CentralFibre.Torsion

/-!
# CF030 · Théorème T

Les quatre sommets sont étiquetés. Chaque ligne paire est constante ou
représente, à complément près, l'un des trois appariements. Un plan tordu
présente les trois appariements. Le plongement construit ci-dessous conserve
le cardinal au moyen de la coordonnée augmentée.
-/

namespace CF030
open CF029

def quad {α : Type} (a b c d : α) (v : Fin 4) : α :=
  match v with | 0 => a | 1 => b | 2 => c | 3 => d

abbrev Cube (d : Nat) := Fin d → Bool
abbrev Target (d : Nat) := Option (Fin d) → Int

def asInt (b : Bool) : Int := if b then 1 else 0

def column {d : Nat} (p : Cube d) : Target d
  | none => 1
  | some i => asInt (p i)

def pattern (k : Fin 3) : Fin 4 → Bool :=
  match k with
  | 0 => quad false true true false
  | 1 => quad false true false true
  | 2 => quad false false true true

def row (kind : Option (Fin 3)) (complement : Bool) (v : Fin 4) : Bool :=
  complement ^^ (kind.elim false (fun k => pattern k v))

/-- Even rows describe an affine plane over F₂. The three types make it twisted. -/
structure Twisted {d : Nat} (p : Fin 4 → Cube d) : Prop where
  even : ∀ i, p 3 i = ((p 0 i ^^ p 1 i) ^^ p 2 i)
  covers : ∀ k : Fin 3, ∃ i, ∀ v, p v i = row (some k) (p 0 i) v

theorem row_cases (a b c : Bool) :
    ∃ k : Option (Fin 3), ∀ v, quad a b c ((a ^^ b) ^^ c) v = row k a v := by
  cases a <;> cases b <;> cases c <;>
    first
    | exact ⟨none, by decide⟩
    | exact ⟨some 0, by decide⟩
    | exact ⟨some 1, by decide⟩
    | exact ⟨some 2, by decide⟩

theorem all_rows {d : Nat} {p : Fin 4 → Cube d} (h : Twisted p) (i : Fin d) :
    ∃ k : Option (Fin 3), ∀ v, p v i = row k (p 0 i) v := by
  obtain ⟨k, hk⟩ := row_cases (p 0 i) (p 1 i) (p 2 i)
  refine ⟨k, fun v => ?_⟩
  have e := hk v
  match v with
  | 0 => exact e
  | 1 => exact e
  | 2 => exact e
  | 3 => exact (h.even i).trans e

theorem distinct_patterns {j k : Fin 3} (h : ∀ v, pattern j v = pattern k v) : j = k := by
  have table : ∀ j k : Fin 3, (∀ v, pattern j v = pattern k v) → j = k := by decide
  exact table j k h

theorem distinct_vertices {d : Nat} {p : Fin 4 → Cube d} (h : Twisted p) :
    Function.Injective p := by
  intro v w e
  have table : ∀ v w : Fin 4, (∀ k, pattern k v = pattern k w) → v = w := by decide
  apply table
  intro k
  obtain ⟨i, hi⟩ := h.covers k
  have hrow := congrFun e i
  rw [hi v, hi w] at hrow
  cases p 0 i <;> simpa [row] using hrow

theorem fourth {d : Nat} (hd : 4 ≤ d) (a b c : Fin d) :
    ∃ e : Fin d, e ≠ a ∧ e ≠ b ∧ e ≠ c := by
  let e (i : Fin 4) : Fin d := ⟨i.val, by omega⟩
  by_contra hn
  have hit (i : Fin 4) : e i = a ∨ e i = b ∨ e i = c := by
    by_contra h
    exact hn ⟨e i, fun he => h (Or.inl he),
      fun he => h (Or.inr (Or.inl he)), fun he => h (Or.inr (Or.inr he))⟩
  rcases hit 0 with h0 | h0 | h0 <;>
    rcases hit 1 with h1 | h1 | h1 <;>
    rcases hit 2 with h2 | h2 | h2 <;>
    rcases hit 3 with h3 | h3 | h3 <;>
    have v0 := congrArg Fin.val h0 <;> have v1 := congrArg Fin.val h1 <;>
    have v2 := congrArg Fin.val h2 <;> have v3 := congrArg Fin.val h3 <;>
    simp [e] at v0 v1 v2 v3 <;> omega

def idx (k : Fin 3) : Fin 5 := ⟨k.val, by omega⟩

/-- Four normalized choices. The first is W1. The others are W2 with one
complement and a permutation of the first three coordinates. -/
def core (k : Option (Fin 3)) : Fin 4 → Nat :=
  match k with
  | none => quad 0 3 5 6
  | some 0 => quad 0 11 13 6
  | some 1 => quad 0 11 5 14
  | some 2 => quad 0 3 13 14

def pairSeeds (k : Option (Fin 3)) : Nat × Nat :=
  match k with
  | none => (8, 9)
  | some 0 => (1, 5)
  | some 1 => (2, 3)
  | some 2 => (4, 5)

def rival (k : Option (Fin 3)) : V4 :=
  match k with
  | none => v4 0 0 (-2) 0 0
  | some 0 => v4 (-2) 0 0 (-2) 0
  | some 1 => v4 0 (-2) 0 (-2) 0
  | some 2 => v4 0 0 (-2) (-2) 0

def dress {α : Type} (p : Fin 4 → α) (x y : α) : List α :=
  [p 0, p 1, p 2, p 3, x, x, y, y]

def seed (k : Option (Fin 3)) : List V4 :=
  dress (fun v => aug (core k v)) (aug (pairSeeds k).1) (aug (pairSeeds k).2)

theorem seed_fails (k : Option (Fin 3)) :
    signed (seed k) 0 = 2 ∧ signed (seed k) (rival k) = 4 ∧ rival k 4 = 0 := by
  match k with
  | none => decide
  | some 0 => decide
  | some 1 => decide
  | some 2 => decide

theorem core_row :
    ∀ (k : Option (Fin 3)) (j : Fin 3) (v : Fin 4),
      aug (core k v) (idx j) = asInt (pattern j v) := by
  intro k
  match k with
  | none => decide
  | some 0 => decide
  | some 1 => decide
  | some 2 => decide

theorem core_fourth :
    ∀ (k : Option (Fin 3)) (v : Fin 4),
      aug (core k v) 3 = asInt (row k false v) := by
  intro k
  match k with
  | none => decide
  | some 0 => decide
  | some 1 => decide
  | some 2 => decide

theorem aug_card (n : Nat) : aug n 4 = 1 := rfl

def augBit (n : Nat) (i : Fin 4) : Bool :=
  match i with
  | 0 => n % 2 == 1
  | 1 => (n / 2) % 2 == 1
  | 2 => (n / 4) % 2 == 1
  | 3 => (n / 8) % 2 == 1

theorem aug_bit (n : Nat) (i : Fin 4) :
    aug n ⟨i.val, by omega⟩ = asInt (augBit n i) := by
  have residue (m : Nat) : (m % 2 : Int) = asInt (m % 2 == 1) := by
    by_cases h : m % 2 = 1 <;> simp [h, asInt] <;> omega
  match i with
  | 0 => exact residue n
  | 1 => exact residue (n / 2)
  | 2 => exact residue (n / 4)
  | 3 => exact residue (n / 8)

abbrev Recipe := Option (Fin 4) × Bool

def emit (r : Recipe) (v : V4) : Int :=
  let x := r.1.elim 0 (fun j => v ⟨j.val, by omega⟩)
  if r.2 then v 4 - x else x

def liftVec {d : Nat} (r : Fin d → Recipe) (v : V4) : Target d
  | none => v 4
  | some i => emit (r i) v

theorem scalar_complement (b x : Bool) :
    (if b then 1 - asInt x else asInt x) = asInt (b ^^ x) := by
  cases b <;> cases x <;> decide

theorem emit_aug (r : Recipe) (n : Nat) :
    emit r (aug n) = asInt (r.2 ^^ r.1.elim false (augBit n)) := by
  rcases r with ⟨j, b⟩
  cases j with
  | none => exact scalar_complement b false
  | some j =>
    change (if b then 1 - aug n ⟨j.val, by omega⟩ else aug n ⟨j.val, by omega⟩) = _
    rw [aug_bit]
    exact scalar_complement b (augBit n j)

def transport {d : Nat} (r : Fin d → Recipe) (loc : Fin 4 → Fin d)
    (h : ∀ j, (r (loc j)).1 = some j) : Lift V4 (Target d) where
  toFun := liftVec r
  map_add a b := by
    funext i
    cases i with
    | none => rfl
    | some i =>
      rcases hr : r i with ⟨j, c⟩
      cases j <;> cases c <;> simp [liftVec, hr, emit] <;> omega
  map_sub a b := by
    funext i
    cases i with
    | none => rfl
    | some i =>
      rcases hr : r i with ⟨j, c⟩
      cases j <;> cases c <;> simp [liftVec, hr, emit] <;> omega
  map_zero := by
    funext i
    cases i with
    | none => rfl
    | some i =>
      rcases hr : r i with ⟨j, c⟩
      cases j <;> cases c <;> simp [liftVec, hr, emit]
  inj := by
    intro a b hab
    have card : a 4 = b 4 := congrFun hab none
    have eq (j : Fin 4) : a ⟨j.val, by omega⟩ = b ⟨j.val, by omega⟩ := by
      have e := congrFun hab (some (loc j))
      change emit (r (loc j)) a = emit (r (loc j)) b at e
      unfold emit at e
      rw [h j] at e
      cases hc : (r (loc j)).2 <;> simp [hc] at e <;> omega
    funext i
    match i with
    | 0 => exact eq 0
    | 1 => exact eq 1
    | 2 => exact eq 2
    | 3 => exact eq 3
    | 4 => exact card

def extend (j : Fin 3) : Fin 4 := ⟨j.val, by omega⟩

noncomputable section
local instance (d : Nat) : DecidableEq (Target d) := Classical.decEq _
local instance (d : Nat) : DecidableEq (Cube d) := Classical.decEq _

/-- Any twisted affine plane in dimension at least four has an eight-column
dressing by two pairs, with an accessible centre of weight 2 and a
same-cardinality competitor of weight 4. -/
theorem T {d : Nat} (hd : 4 ≤ d) (p : Fin 4 → Cube d) (hp : Twisted p) :
    ∃ x y : Cube d, ∃ t : Target d,
      t none = 0 ∧ signed ((dress p x y).map column) 0 = 2 ∧
      signed ((dress p x y).map column) t = 4 := by
  classical
  let a (j : Fin 3) := Classical.choose (hp.covers j)
  have ha (j : Fin 3) (v : Fin 4) : p v (a j) = row (some j) (p 0 (a j)) v :=
    Classical.choose_spec (hp.covers j) v
  have ainj : Function.Injective a := by
    intro j k e
    apply distinct_patterns
    intro v
    have hj := ha j v
    have hk := ha k v
    rw [e] at hj
    have h := hj.symm.trans hk
    cases p 0 (a k) <;> simpa [row] using h
  obtain ⟨b, hb0, hb1, hb2⟩ := fourth hd (a 0) (a 1) (a 2)
  have hb (j : Fin 3) : b ≠ a j := by
    match j with | 0 => exact hb0 | 1 => exact hb1 | 2 => exact hb2
  obtain ⟨k, hk⟩ := all_rows hp b
  let kind (i : Fin d) := Classical.choose (all_rows hp i)
  have hkind (i : Fin d) (v : Fin 4) : p v i = row (kind i) (p 0 i) v :=
    Classical.choose_spec (all_rows hp i) v
  let r (i : Fin d) : Recipe :=
    (if i = b then some 3
     else if e : ∃ j, a j = i then some (extend (Classical.choose e))
     else (kind i).map extend, p 0 i)
  let loc (j : Fin 4) : Fin d :=
    match j with | 0 => a 0 | 1 => a 1 | 2 => a 2 | 3 => b
  have hr_a (j : Fin 3) : (r (a j)).1 = some (extend j) := by
    have ex : ∃ z, a z = a j := ⟨j, rfl⟩
    have eq := ainj (Classical.choose_spec ex)
    simp [r, Ne.symm (hb j), ex, eq]
  have hr_b : (r b).1 = some 3 := by simp [r]
  have hloc (j : Fin 4) : (r (loc j)).1 = some j := by
    match j with
    | 0 => exact hr_a 0
    | 1 => exact hr_a 1
    | 2 => exact hr_a 2
    | 3 => exact hr_b
  let L := transport r loc hloc
  have hcore (v : Fin 4) : L.toFun (aug (core k v)) = column (p v) := by
    funext i
    cases i with
    | none => rfl
    | some i =>
      change emit (r i) (aug (core k v)) = asInt (p v i)
      have eval (j : Fin 3) (e : (r i).1 = some (extend j))
          (line : p v i = row (some j) (p 0 i) v) :
          emit (r i) (aug (core k v)) = asInt (p v i) := by
        unfold emit
        rw [e]
        change (if p 0 i then 1 - aug (core k v) (idx j)
                else aug (core k v) (idx j)) = _
        rw [core_row, line]
        exact scalar_complement _ _
      by_cases e : i = b
      · subst i
        unfold emit
        rw [hr_b]
        change (if p 0 b then 1 - aug (core k v) 3 else aug (core k v) 3) = _
        rw [core_fourth, hk v]
        simpa [row] using scalar_complement (p 0 b) (row k false v)
      · by_cases s : ∃ j, a j = i
        · obtain ⟨j, rfl⟩ := s
          exact eval j (hr_a j) (ha j v)
        · have spec : (r i).1 = (kind i).map extend := by simp [r, e, s]
          cases c : kind i with
          | none =>
            have hn : (r i).1 = none := by simp [spec, c]
            unfold emit
            rw [hn, hkind i v, c]
            exact scalar_complement _ false
          | some j =>
            exact eval j (by simp [spec, c]) (by simpa [c] using hkind i v)
  let fromSeed (n : Nat) : Cube d :=
    fun i => (r i).2 ^^ (r i).1.elim false (augBit n)
  have hext (n : Nat) : L.toFun (aug n) = column (fromSeed n) := by
    funext i
    cases i with
    | none => rfl
    | some i => exact emit_aug (r i) n
  have hconfig : (seed k).map L.toFun =
      (dress p (fromSeed (pairSeeds k).1) (fromSeed (pairSeeds k).2)).map column := by
    simp [seed, dress, hcore, hext]
  obtain ⟨hc, ht, hzero⟩ := seed_fails k
  refine ⟨fromSeed (pairSeeds k).1, fromSeed (pairSeeds k).2, L.toFun (rival k), hzero, ?_, ?_⟩
  · rw [← hconfig, centre_map L, hc]
  · rw [← hconfig, signed_map L, ht]

/-- In the resulting list, precisely the original four profiles have odd
multiplicity, including when a dressing pair repeats a plane vertex. -/
theorem T_exactSupport {d : Nat} (hd : 4 ≤ d) (p : Fin 4 → Cube d) (hp : Twisted p) :
    ∃ x y : Cube d, ∃ t : Target d,
      (dress p x y).length = 8 ∧
      (∀ q, ((dress p x y).count q) % 2 = 1 ↔ q ∈ [p 0, p 1, p 2, p 3]) ∧
      t none = 0 ∧ signed ((dress p x y).map column) 0 = 2 ∧
      signed ((dress p x y).map column) t = 4 := by
  obtain ⟨x, y, t, ht, hc, hr⟩ := T hd p hp
  refine ⟨x, y, t, rfl, ?_, ht, hc, hr⟩
  let base := [p 0, p 1, p 2, p 3]
  have ne {i j : Fin 4} (h : i ≠ j) : p i ≠ p j :=
    fun e => h (distinct_vertices hp e)
  have unique : base.Nodup := by
    simp [base, List.nodup_cons, ne (i := 0) (j := 1) (by decide),
      ne (i := 0) (j := 2) (by decide), ne (i := 0) (j := 3) (by decide),
      ne (i := 1) (j := 2) (by decide), ne (i := 1) (j := 3) (by decide),
      ne (i := 2) (j := 3) (by decide)]
  intro q
  change ((base ++ [x, x, y, y]).count q) % 2 = 1 ↔ q ∈ base
  rw [List.count_append, unique.count]
  by_cases h : q ∈ base <;> by_cases hx : x = q <;> by_cases hy : y = q <;>
    simp [h, hx, hy]

end
end CF030

#print axioms CF030.T
#print axioms CF030.T_exactSupport
