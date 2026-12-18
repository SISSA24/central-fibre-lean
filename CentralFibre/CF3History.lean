import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Tactic.NormNum

namespace CentralFibre016

abbrev Score := Fin 4 → Int

noncomputable section
local instance : DecidableEq Score := Classical.decEq _

noncomputable def signed : List Score → Score → Nat
  | [], s => if s = 0 then 1 else 0
  | a::xs, s => signed xs (s-a) + signed xs (s+a)

noncomputable def splitCount : List Score → Score → Score → Nat
  | [], u, v => signed [] u * signed [] v
  | a::xs, u, v =>
    splitCount xs (u-a) v + splitCount xs (u+a) v +
      (splitCount xs u (v-a) + splitCount xs u (v+a))

/-- Complementation for scores with doubled centred coordinates. -/
theorem signed_complement (xs : List Score) (s : Score) :
    signed xs (-s) = signed xs s := by
  classical
  induction xs generalizing s with
  | nil => simp [signed, neg_eq_zero]
  | cons a xs ih =>
    rw [signed, signed, show -s-a = -(s+a) by
          ext i; change -s i-a i = -(s i+a i); omega,
        show -s+a = -(s-a) by
          ext i; change -s i+a i = -(s i-a i); omega,
        ih (s+a), ih (s-a), Nat.add_comm]

/-- Rotate the two selections into common and different occurrences. -/
theorem rotated_product (xs : List Score) (u v : Score) :
    signed xs (u+v) * signed xs (u-v) = splitCount xs u v := by
  classical
  induction xs generalizing u v with
  | nil =>
    simp only [splitCount, signed]
    by_cases h : u=0 ∧ v=0
    · rcases h with ⟨rfl,rfl⟩
      simp
    · have h' : ¬ (u+v=0 ∧ u-v=0) := by
        rintro ⟨ha,hb⟩
        apply h
        constructor
        · ext i
          have ha' := congrFun ha i
          have hb' := congrFun hb i
          change u i+v i=0 at ha'
          change u i-v i=0 at hb'
          change u i=0
          omega
        · ext i
          have ha' := congrFun ha i
          have hb' := congrFun hb i
          change u i+v i=0 at ha'
          change u i-v i=0 at hb'
          change v i=0
          omega
      by_cases h₁ : u=0 <;> by_cases h₂ : u+v=0 <;>
      by_cases h₃ : v=0 <;> by_cases h₄ : u-v=0 <;>
      simp_all
  | cons a xs ih =>
    have hminus : signed xs (u+v-a) * signed xs (u-v-a) =
        splitCount xs (u-a) v := by
      rw [show u+v-a=(u-a)+v by ext i; simp only [Pi.add_apply, Pi.sub_apply]; omega,
          show u-v-a=(u-a)-v by ext i; simp only [Pi.sub_apply]; omega]
      exact ih (u-a) v
    have hplus : signed xs (u+v+a) * signed xs (u-v+a) =
        splitCount xs (u+a) v := by
      rw [show u+v+a=(u+a)+v by ext i; simp only [Pi.add_apply]; omega,
          show u-v+a=(u+a)-v by ext i; simp only [Pi.add_apply, Pi.sub_apply]; omega]
      exact ih (u+a) v
    have hminus' : signed xs (u+v-a) * signed xs (u-v+a) =
        splitCount xs u (v-a) := by
      rw [show u+v-a=u+(v-a) by ext i; simp only [Pi.add_apply, Pi.sub_apply]; omega,
          show u-v+a=u-(v-a) by ext i; simp only [Pi.add_apply, Pi.sub_apply]; omega]
      exact ih u (v-a)
    have hplus' : signed xs (u+v+a) * signed xs (u-v-a) =
        splitCount xs u (v+a) := by
      rw [show u+v+a=u+(v+a) by ext i; simp only [Pi.add_apply]; omega,
          show u-v-a=u-(v+a) by ext i; simp only [Pi.add_apply, Pi.sub_apply]; omega]
      exact ih u (v+a)
    simp only [signed, splitCount, Nat.add_mul, Nat.mul_add]
    rw [hminus,hplus,hminus',hplus']
    omega

def partitions : List Score → List (List Score × List Score)
  | [] => [([], [])]
  | a::xs =>
    (partitions xs).map (fun q => (a::q.1,q.2)) ++
      (partitions xs).map (fun q => (q.1,a::q.2))

def sumN (xs : List α) (f : α → Nat) : Nat := (xs.map f).sum

theorem sumN_append (xs ys : List α) (f : α → Nat) :
    sumN (xs++ys) f = sumN xs f + sumN ys f := by
  induction xs with
  | nil => simp [sumN]
  | cons x xs ih =>
    simp only [sumN, List.cons_append, List.map_cons, List.sum_cons] at *
    omega

theorem sumN_map (xs : List α) (f : α → β) (g : β → Nat) :
    sumN (xs.map f) g = sumN xs (fun x => g (f x)) := by
  simp [sumN, List.map_map, Function.comp_def]

theorem sumN_add (xs : List α) (f g : α → Nat) :
    sumN xs (fun x => f x + g x) = sumN xs f + sumN xs g := by
  induction xs with
  | nil => simp [sumN]
  | cons x xs ih =>
    simp only [sumN, List.map_cons, List.sum_cons] at *
    omega

theorem splitCount_partitions (xs : List Score) (u v : Score) :
    splitCount xs u v =
      sumN (partitions xs) (fun q => signed q.1 u * signed q.2 v) := by
  induction xs generalizing u v with
  | nil => simp [partitions,sumN,splitCount]
  | cons a xs ih =>
    simp only [splitCount, partitions, sumN_append, sumN_map, signed, Nat.add_mul,
      Nat.mul_add, sumN_add]
    rw [← ih (u-a) v, ← ih (u+a) v, ← ih u (v-a), ← ih u (v+a)]

/-- Complete labelled recombination, with repeated entries counted separately. -/
theorem recombination_labelled (xs : List Score) (v : Score) :
    signed xs v * signed xs v =
      sumN (partitions xs) (fun q => signed q.1 0 * signed q.2 v) := by
  have h := rotated_product xs 0 v
  simpa only [zero_add, zero_sub, signed_complement, splitCount_partitions] using h

def properPartitions : List α → List (List α × List α)
  | [] => []
  | [_] => []
  | a::b::xs =>
    (properPartitions (b::xs)).map (fun q => (a::q.1,q.2)) ++
      (properPartitions (b::xs)).map (fun q => (q.1,a::q.2)) ++
        [([a],b::xs),(b::xs,[a])]

theorem partition_endpoints (xs : List Score) (hn : xs ≠ [])
    (f : List Score × List Score → Nat) :
    sumN (partitions xs) f = f (xs,[]) + f ([],xs) + sumN (properPartitions xs) f := by
  induction xs generalizing f with
  | nil => exact False.elim (hn rfl)
  | cons a xs ih =>
    cases xs with
    | nil => simp [partitions, properPartitions, sumN]
    | cons b xs =>
      rw [partitions, sumN_append, sumN_map, sumN_map,
        ih (by simp) (fun q => f (a::q.1,q.2)), ih (by simp) (fun q => f (q.1,a::q.2))]
      simp only [properPartitions, sumN_append, sumN_map]
      have h := show sumN [([a],b::xs),(b::xs,[a])] f = f ([a],b::xs)+f (b::xs,[a]) by
        simp [sumN]
      rw [h]
      omega

noncomputable def properTotal (xs : List Score) (v : Score) : Nat :=
    sumN (properPartitions xs) (fun q => signed q.1 0 * signed q.2 v)

theorem recombination_endpoints (xs : List Score) (hn : xs ≠ []) (v : Score) :
    signed xs v * signed xs v =
      signed xs v + (if v=0 then signed xs 0 else 0) + properTotal xs v := by
  rw [recombination_labelled, partition_endpoints xs hn]
  by_cases hv : v=0 <;> simp [hv, signed, properTotal]

/-- Full labelled signed deficit identity; subtraction is in Int. -/
theorem deficit_labelled (xs : List Score) (hn : xs ≠ []) (v : Score) (hv : v ≠ 0) :
    ((signed xs 0 : Int)-(signed xs v : Int))*
      ((signed xs 0 : Int)+(signed xs v : Int)-1) =
        (signed xs 0 : Int)+(properTotal xs 0 : Int)-(properTotal xs v : Int) := by
  have h0 := recombination_endpoints xs hn 0
  have hs := recombination_endpoints xs hn v
  simp only [ite_true] at h0
  simp only [if_neg hv] at hs
  have h0' := congrArg Int.ofNat h0
  have hs' := congrArg Int.ofNat hs
  push_cast at h0' hs'
  grind

/-- L2 over signed differences, after extracting the two endpoint terms. -/
theorem deficit_algebra (f0 fs g b other : Int)
    (h : f0*f0-fs*fs = (f0-fs)+f0+g-b+other) :
    (f0-fs)*(f0+fs-1)=f0+g-b+other := by grind

theorem strict_from_deficit (f0 fs proper : Int) (h0 : 0 < f0) (hp : 0 ≤ proper)
    (h : (f0-fs)*(f0+fs-1)=f0+proper) :
    fs < f0 := by
  by_contra hn
  have h1 : f0-fs ≤ 0 := by omega
  have h2 : 0 ≤ f0+fs-1 := by omega
  have h3 := mul_nonpos_of_nonpos_of_nonneg h1 h2
  omega

theorem conditional_compensation (f0 fs g b b1 c other : Int)
    (h0 : 0 < f0) (hb : b ≤ b1) (hm : b1 ≤ f0+g+c) (hc : c ≤ other)
    (h : (f0-fs)*(f0+fs-1)=f0+g-b+other) :
    fs ≤ f0 := by
  by_contra hn
  have h1 : f0-fs < 0 := by omega
  have h2 : 0 < f0+fs-1 := by omega
  have h3 := mul_neg_of_neg_of_pos h1 h2
  omega

theorem proper_right_shorter (xs : List Score) (pr : List Score × List Score)
    (hp : pr ∈ properPartitions xs) : pr.2.length < xs.length := by
  induction xs generalizing pr with
  | nil => simp [properPartitions] at hp
  | cons a xs ih =>
    cases xs with
    | nil => simp [properPartitions] at hp
    | cons b ys =>
      simp only [properPartitions, List.mem_append, List.mem_map, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      rcases hp with h | h
      · rcases h with ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩
        · have hs := ih q hq
          simp only [List.length_cons] at *
          omega
        · have hs := ih q hq
          simp only [List.length_cons] at *
          omega
      · rcases h with rfl | rfl <;> simp

theorem sumN_mono (xs : List α) (f g : α → Nat) (h : ∀ a ∈ xs, f a ≤ g a) :
    sumN xs f ≤ sumN xs g := by
  induction xs with
  | nil => simp [sumN]
  | cons a ys ih =>
    exact Nat.add_le_add (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

/-- In a hereditary class, vanishing on inaccessible residuals suffices for strictness. -/
theorem strict_by_residuals (K : List Score → Prop) (v : Score) (hv : v ≠ 0)
    (closed : ∀ xs, K xs → ∀ pr ∈ properPartitions xs, K pr.2)
    (vanish : ∀ xs, K xs → ∀ pr ∈ properPartitions xs,
      0 < signed pr.1 0 → signed pr.2 0 = 0 → signed pr.2 v = 0)
    (xs : List Score) (hk : K xs) (ha : 0 < signed xs 0) : signed xs v < signed xs 0 := by
  by_cases hn : xs=[]
  · subst xs
    simp [signed, hv]
  have hsum : properTotal xs v ≤ properTotal xs 0 := by
    unfold properTotal
    apply sumN_mono
    intro pr hp
    by_cases hc : signed pr.1 0 = 0
    · simp [hc]
    apply Nat.mul_le_mul_left
    by_cases h0 : signed pr.2 0 = 0
    · rw [vanish xs hk pr hp (by omega) h0,h0]
    · exact Nat.le_of_lt (strict_by_residuals K v hv closed vanish pr.2
        (closed xs hk pr hp) (by omega))
  have hin : 0 ≤ (properTotal xs 0 : Int)-(properTotal xs v : Int) := by omega
  have h := deficit_labelled xs hn v hv
  have hout := strict_from_deficit (signed xs 0) (signed xs v)
      ((properTotal xs 0 : Int)-(properTotal xs v : Int)) (by omega) hin (by grind)
  omega
termination_by xs.length
decreasing_by exact proper_right_shorter xs pr hp

def bit (w j : Nat) : Nat := (w / 2^j) % 2
def parityWords : List Nat :=
    [0,255,85,170,51,204,15,240,153,102,165,90,195,60,105,150]
def tetraWords : List Nat := [105,150]
def weightOn (w j : Nat) : Nat :=
  ((List.range 8).map (fun p => bit w p * if j=3 then 1 else bit p j)).sum
def evenWord (w : Nat) : Bool :=
    (List.range 4).all (fun j => (weightOn w j)%2 == 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem parity_word_classification :
    ∀ w : Fin 256, evenWord w.val = parityWords.contains w.val := by decide

-- A minimal central submask for each balanced word other than the two tetrahedra.
def centreMask : Nat → Nat
  | 0 => 0 | 255 => 105
  | 85 => 65 | 170 => 130 | 51 => 33 | 204 => 132 | 15 => 9 | 240 => 144
  | 153 => 129 | 102 => 66 | 165 => 129 | 90 => 24 | 195 => 129 | 60 => 36
  | _ => 0
def centresWord (w u : Nat) : Bool :=
    (List.range 8).all (fun p => decide (bit u p ≤ bit w p)) &&
    (List.range 4).all (fun j => 2 * weightOn u j == weightOn w j)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem central_word_witnesses :
    ∀ w : Fin 256, evenWord w.val && !(tetraWords.contains w.val) →
        centresWord w.val (centreMask w.val) := by decide

/-- Doubled coordinates in tetrahedron 000,110,101,011. -/
theorem tetra_even_system (a b c d x y z : Int)
    (hh : a+b+c+d=0) (hx : b+c=2*x) (hy : b+d=2*y) (hz : c+d=2*z) :
    a=-(x+y+z) ∧ b=x+y-z ∧ c=x-y+z ∧ d= -x+y+z := by omega

/-- The complementary tetrahedron 111,001,010,100 has the opposite coordinates. -/
theorem tetra_odd_system (a b c d x y z : Int)
    (hh : a+b+c+d=0) (hx : a+d=2*x) (hy : a+c=2*y) (hz : a+b=2*z) :
    a=x+y+z ∧ b= -x-y+z ∧ c= -x+y-z ∧ d=x-y-z := by omega

theorem tetra_displacement_parity (a x y z : Int) (ha : a%2=1)
    (hs : a=x+y+z ∨ a=-(x+y+z)) : (x+y+z)%2=1 := by omega

theorem doubled_occupancy (n z : Int) :
    (∃ m : Int, 0≤m ∧ m≤n ∧ 2*m-n=z) ↔ |z|≤n ∧ z%2 = n%2 := by
  constructor
  · rintro ⟨m,hm,hm',hz⟩
    exact ⟨abs_le.mpr ⟨by omega,by omega⟩,by omega⟩
  · rintro ⟨ha,hp⟩
    obtain ⟨hl,hu⟩ := abs_le.mp ha
    exact ⟨(n+z)/2,by omega,by omega,by omega⟩

theorem mixed_ratio (a b : Rat) (ha : 0≤a) (hb : 0≤b) :
    1-(a/(a+1))*(b/(b+1)) = (a+b+1)/((a+1)*(b+1)) := by
  have ha' : 0 < a+1 := by grind
  have hb' : 0 < b+1 := by grind
  have hn := ne_of_gt (mul_pos ha' hb')
  calc
    _ = ((a+1)*(b+1))/((a+1)*(b+1))-(a*b)/((a+1)*(b+1)) := by
      rw [div_self hn, div_mul_div_comm]
    _ = _ := by
      rw [← sub_div]
      congr 1
      grind

/-- For the formulas of the antipodal F4 family, the comparison is strict. -/
theorem antipodal_margin (m l k j : Int)
    (hm : 1≤m) (hl : 1≤l) (hk : 0≤k) (hj : 0≤j) (hkm : k≤m) (hjl : j≤l) :
    2*m*l*(k+j) < 8*m*l*(m+l-1)+2*k*j*(k+j-1) := by
  have ha : 0 < 8*(m+l-1)-2*(k+j) := by omega
  have hb : 0 < m*l := mul_pos (by omega) (by omega)
  have h := mul_pos hb ha
  have hkj : 0 ≤ 2*k*j*(k+j-1) := by
    by_cases hz : k=0 ∨ j=0
    · rcases hz with h | h <;> simp [h]
    · exact mul_nonneg (mul_nonneg (mul_nonneg (by decide) hk) hj) (by omega)
  grind

#print axioms signed_complement
#print axioms rotated_product
#print axioms splitCount_partitions
#print axioms recombination_labelled
#print axioms deficit_labelled
#print axioms deficit_algebra
#print axioms strict_from_deficit
#print axioms conditional_compensation
#print axioms strict_by_residuals
#print axioms parity_word_classification
#print axioms central_word_witnesses
#print axioms tetra_even_system
#print axioms tetra_odd_system
#print axioms tetra_displacement_parity
#print axioms doubled_occupancy
#print axioms mixed_ratio
#print axioms antipodal_margin


abbrev Counts := Fin 8 → Int

def moment (a : Counts) (j : Fin 4) : Int :=
  if j=0 then a 1+a 3+a 5+a 7
  else if j=1 then a 2+a 3+a 6+a 7
  else if j=2 then a 4+a 5+a 6+a 7
  else a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7

def centreFeasible (n : Counts) : Prop :=
  ∃ z : Counts, (∀ p, |z p|≤n p ∧ (z p)%2=(n p)%2) ∧ ∀ j, moment z j=0

def pureTetra (n : Counts) : Prop :=
  ∃ w : Fin 256, tetraWords.contains w.val ∧
    ∀ p : Fin 8, if bit w.val p.val=1 then (n p)%2=1 else n p=0

def parityDigit (n : Counts) (p : Fin 8) : Nat := (n p % 2).toNat

def parityBits (n : Counts) : Nat :=
  parityDigit n 0 + 2*(parityDigit n 1 + 2*(parityDigit n 2 +
    2*(parityDigit n 3 + 2*(parityDigit n 4 + 2*(parityDigit n 5 +
    2*(parityDigit n 6 + 2*parityDigit n 7))))))

theorem parityBits_lt (n : Counts) : parityBits n < 256 := by
  unfold parityBits parityDigit
  omega

theorem bits_range (w j : Nat) : bit w j = 0 ∨ bit w j = 1 := by
  unfold bit
  omega

theorem finEight (p : Fin 8) :
    p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 := by
  have h : ∀ i : Fin 8, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by decide
  exact h p

theorem finFour (p : Fin 4) : p=0 ∨ p=1 ∨ p=2 ∨ p=3 := by
  have h : ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide
  exact h p

theorem prepend_digit_zero (b w : Nat) (hb : b<2) : bit (b+2*w) 0=b := by
  norm_num [bit]
  omega

theorem prepend_digit_succ (b w j : Nat) (hb : b<2) :
    bit (b+2*w) (j+1)=bit w j := by
  have h : (b+2*w)/2=w := by omega
  unfold bit
  rw [pow_succ', ← Nat.div_div_eq_div_mul, h]

theorem parityBits_at (n : Counts) (p : Fin 8) :
    (bit (parityBits n) p.val : Int) = n p % 2 := by
  have h (p : Fin 8) : parityDigit n p < 2 := by unfold parityDigit; omega
  have hc (p : Fin 8) : (parityDigit n p : Int) = n p%2 := by unfold parityDigit; omega
  have last : bit (parityDigit n 7) 0 = parityDigit n 7 := by
    norm_num [bit]
    have h7 := h 7
    omega
  rcases finEight p with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | change (bit _ 0 : Int) = _
    | change (bit _ 1 : Int) = _
    | change (bit _ 2 : Int) = _
    | change (bit _ 3 : Int) = _
    | change (bit _ 4 : Int) = _
    | change (bit _ 5 : Int) = _
    | change (bit _ 6 : Int) = _
    | change (bit _ 7 : Int) = _
    norm_num [parityBits, prepend_digit_zero, prepend_digit_succ, h, hc, last]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem evenWord_of_moment :
    ∀ w : Fin 256, (∀ j : Fin 4, moment (fun p => (bit w.val p.val : Int)) j % 2 = 0) →
      evenWord w.val := by decide

theorem parityBits_even (n : Counts) (hn : ∀ j, moment n j%2=0) :
    evenWord (parityBits n) := by
  apply evenWord_of_moment ⟨parityBits n, parityBits_lt n⟩
  intro j
  change moment (fun p => (bit (parityBits n) p.val : Int)) j % 2 = 0
  have h := hn j
  simp only [parityBits_at]
  rcases finFour j with rfl | rfl | rfl | rfl <;>
    norm_num [moment] at * <;> omega

def regularDeviation (w : Nat) (p : Fin 8) : Int :=
    2*(bit (centreMask w) p.val : Int)-(bit w p.val : Int)

def tetrDeviation (w : Nat) (o p : Fin 8) : Int :=
    if p=o then 2 else if bit w p.val=0 then 0 else if p.val+o.val=7 then 1 else -1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem regular_deviation_certificate :
    ∀ w : Fin 256, evenWord w.val && !(tetraWords.contains w.val) →
        (∀ p, |regularDeviation w.val p| ≤ (bit w.val p.val : Int) ∧
              regularDeviation w.val p % 2 = (bit w.val p.val : Int)) ∧
        (∀ j, moment (regularDeviation w.val) j = 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem tetra_deviation_certificate :
    ∀ w : Fin 256, tetraWords.contains w.val → ∀ o : Fin 8, bit w.val o.val=0 →
        (∀ p, |tetrDeviation w.val o p| ≤ (if p=o then 2 else (bit w.val p.val : Int)) ∧
              tetrDeviation w.val o p % 2 = (bit w.val p.val : Int)) ∧
        (∀ j, moment (tetrDeviation w.val o) j = 0) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem tetra_mask_cases (w : Fin 256) (hw : tetraWords.contains w.val) :
    w.val=105 ∨ w.val=150 := by
  have h : ∀ w : Fin 256, tetraWords.contains w.val → w.val=105 ∨ w.val=150 := by decide
  exact h w hw

/-- A signed selection on a pure odd tetrahedron can reach only odd displacements. -/
theorem pure_tetra_moments (z : Counts) (w : Fin 256) (hw : tetraWords.contains w.val)
    (out : ∀ p : Fin 8, bit w.val p.val=0 → z p=0)
    (inside : ∀ p : Fin 8, bit w.val p.val=1 → (z p)%2=1)
    (x y v : Int) (h0 : moment z 0=2*x) (h1 : moment z 1=2*y)
    (h2 : moment z 2=2*v) (h3 : moment z 3=0) : (x+y+v)%2=1 := by
  rcases tetra_mask_cases w hw with h | h
  · have z1 := out 1 (by rw [h]; decide)
    have z2 := out 2 (by rw [h]; decide)
    have z4 := out 4 (by rw [h]; decide)
    have z7 := out 7 (by rw [h]; decide)
    have zp := inside 0 (by rw [h]; decide)
    norm_num [moment,z1,z2,z4,z7] at h0 h1 h2 h3
    omega
  · have z0 := out 0 (by rw [h]; decide)
    have z3 := out 3 (by rw [h]; decide)
    have z5 := out 5 (by rw [h]; decide)
    have z6 := out 6 (by rw [h]; decide)
    have zp := inside 7 (by rw [h]; decide)
    norm_num [moment,z0,z3,z5,z6] at h0 h1 h2 h3
    omega

/-- L4 as feasibility of the signed occupation equations, for arbitrary multiplicities. -/
theorem centre_feasibility_classification (n : Counts) (nn : ∀ p, 0≤n p)
    (even : ∀ j, moment n j%2=0) : centreFeasible n ↔ ¬ pureTetra n := by
  constructor
  · rintro ⟨z,hz,hq⟩ ⟨w,hw,hpattern⟩
    have out : ∀ p : Fin 8, bit w.val p.val=0 → z p=0 := by
      intro p hp
      have hn := hpattern p
      simp [hp] at hn
      have h := abs_le.mp (hz p).1
      omega
    have inside : ∀ p : Fin 8, bit w.val p.val=1 → z p%2=1 := by
      intro p hp
      have hn := hpattern p
      simp [hp] at hn
      exact (hz p).2.trans hn
    have h := pure_tetra_moments z w hw out inside 0 0 0
    simpa using h (by simpa using hq 0) (by simpa using hq 1)
      (by simpa using hq 2) (hq 3)
  · intro hn
    let w : Fin 256 := ⟨parityBits n, parityBits_lt n⟩
    have ew : evenWord w.val := parityBits_even n even
    have bp (p : Fin 8) : (bit w.val p.val : Int)=n p%2 := parityBits_at n p
    have hb (p : Fin 8) : (bit w.val p.val : Int)≤n p := by
      rw [bp]
      have h := nn p
      omega
    by_cases hw : tetraWords.contains w.val
    · by_cases ho : ∃ o : Fin 8, bit w.val o.val=0 ∧ 0<n o
      · obtain ⟨o,hbo,hno⟩ := ho
        obtain ⟨hc,hm⟩ := tetra_deviation_certificate w hw o hbo
        refine ⟨tetrDeviation w.val o,?_ ,hm⟩
        intro p
        refine ⟨le_trans (hc p).1 ?_,(hc p).2.trans (bp p)⟩
        by_cases h : p=o
        · subst p
          simp only [ite_true]
          have he := bp o
          rw [hbo] at he
          omega
        · simpa [h] using hb p
      · exfalso
        apply hn
        refine ⟨w,hw,?_⟩
        intro p
        rcases bits_range w.val p.val with h | h
        · have hnot : ¬ 0<n p := fun hp => ho ⟨p,h,hp⟩
          simp [h]
          have hp := nn p
          omega
        · simpa [h,eq_comm] using bp p
    · have hval : (evenWord w.val && !(tetraWords.contains w.val)) = true := by
        cases h : tetraWords.contains w.val with
        | false => rw [ew]; decide
        | true => exact False.elim (hw h)
      obtain ⟨hc,hm⟩ := regular_deviation_certificate w hval
      exact ⟨regularDeviation w.val,fun p => ⟨le_trans (hc p).1 (hb p),(hc p).2.trans (bp p)⟩,hm⟩

#print axioms parityBits_at
#print axioms parityBits_even
#print axioms regular_deviation_certificate
#print axioms tetra_deviation_certificate
#print axioms pure_tetra_moments
#print axioms centre_feasibility_classification


def unitProfile (p : Fin 8) : Counts := fun i => if i=p then 1 else 0
def cubeScore (p : Fin 8) : Score := moment (unitProfile p)

def multiplicities : List (Fin 8) → Counts
  | [] => 0
  | p::xs => multiplicities xs + unitProfile p

def admissible (n z : Counts) : Prop :=
  ∀ p, |z p|≤n p ∧ (z p)%2=(n p)%2

theorem moment_zero : moment (0 : Counts) = 0 := by
  ext j
  rcases finFour j with rfl | rfl | rfl | rfl <;> decide

theorem moment_add (n z : Counts) : moment (n+z)=moment n+moment z := by
  ext j
  rcases finFour j with rfl | rfl | rfl | rfl <;> norm_num [moment,Pi.add_apply] <;> omega

theorem moment_sub (n z : Counts) : moment (n-z)=moment n-moment z := by
  ext j
  rcases finFour j with rfl | rfl | rfl | rfl <;> norm_num [moment,Pi.sub_apply] <;> omega

theorem multiplicities_nonneg (xs : List (Fin 8)) (p : Fin 8) :
    0≤multiplicities xs p := by
  induction xs with
  | nil => exact (show 0≤(0 : Int) by decide)
  | cons q xs ih =>
    simp only [multiplicities, Pi.add_apply, unitProfile]
    split <;> omega

theorem admissible_extend (n z : Counts) (p : Fin 8) (hz : admissible n z) :
    admissible (n+unitProfile p) (z+unitProfile p) ∧
    admissible (n+unitProfile p) (z-unitProfile p) := by
  constructor <;> intro i <;>
    obtain ⟨hb,hp⟩ := hz i <;> obtain ⟨hlo,hup⟩ := abs_le.mp hb <;>
    simp only [Pi.add_apply,Pi.sub_apply,unitProfile,abs_le] <;>
    split <;> omega

theorem admissible_shrink (n z : Counts) (p : Fin 8) (hn : 0≤n p)
    (hz : admissible (n+unitProfile p) z) :
    admissible n (z-unitProfile p) ∨ admissible n (z+unitProfile p) := by
  by_cases hl : 1-n p≤z p
  · left
    intro i
    obtain ⟨hb,hp⟩ := hz i
    obtain ⟨hlo,hup⟩ := abs_le.mp hb
    by_cases h : i=p
    · subst i
      simp only [Pi.add_apply,Pi.sub_apply,unitProfile,ite_true,abs_le] at *
      omega
    · simpa [Pi.add_apply,Pi.sub_apply,unitProfile,h] using hz i
  · right
    intro i
    obtain ⟨hb,hp⟩ := hz i
    obtain ⟨hlo,hup⟩ := abs_le.mp hb
    by_cases h : i=p
    · subst i
      simp only [Pi.add_apply,unitProfile,ite_true,abs_le] at *
      omega
    · simpa [Pi.add_apply,unitProfile,h] using hz i

/-- An occupation deviation is feasible exactly when the labelled fibre is nonempty. -/
theorem signed_positive_iff (xs : List (Fin 8)) (s : Score) :
    0 < signed (xs.map cubeScore) s ↔
      ∃ z, admissible (multiplicities xs) z ∧ moment z=s := by
  classical
  induction xs generalizing s with
  | nil =>
    simp only [List.map_nil, signed, multiplicities]
    constructor
    · intro hs
      have h : s=0 := by by_contra h; simp [h] at hs
      exact ⟨0,fun _ => by
        change |(0 : Int)| ≤ 0 ∧ (0 : Int)%2=0%2
        decide, moment_zero.trans h.symm⟩
    · rintro ⟨z,hz,hm⟩
      have hz0 : z=0 := by
        ext p
        have h := abs_le.mp (hz p).1
        change -0 ≤ z p ∧ z p≤0 at h
        change z p=0
        omega
      subst z
      simp [← hm,moment_zero]
  | cons p xs ih =>
    simp only [List.map_cons, signed, multiplicities, Nat.add_pos_iff_pos_or_pos, ih]
    constructor
    · rintro (⟨z,hz,hm⟩ | ⟨z,hz,hm⟩)
      · refine ⟨z+unitProfile p,(admissible_extend _ _ _ hz).1,?_⟩
        rw [moment_add,hm]
        exact sub_add_cancel s (cubeScore p)
      · refine ⟨z-unitProfile p,(admissible_extend _ _ _ hz).2,?_⟩
        rw [moment_sub,hm]
        exact add_sub_cancel_right s (cubeScore p)
    · rintro ⟨z,hz,hm⟩
      rcases admissible_shrink _ _ _ (multiplicities_nonneg xs p) hz with h | h
      · exact Or.inl ⟨z-unitProfile p,h,by rw [moment_sub,hm]; rfl⟩
      · exact Or.inr ⟨z+unitProfile p,h,by rw [moment_add,hm]; rfl⟩

theorem moments_mod_two (n z : Counts) (hz : admissible n z) (j : Fin 4) :
    moment n j%2=moment z j%2 := by
  have hp (p : Fin 8) := (hz p).2
  have h0 := hp 0; have h1 := hp 1; have h2 := hp 2; have h3 := hp 3
  have h4 := hp 4; have h5 := hp 5; have h6 := hp 6; have h7 := hp 7
  rcases finFour j with rfl | rfl | rfl | rfl <;> norm_num [moment] <;> omega

theorem pure_tetra_vanishing (n : Counts) (hbad : pureTetra n)
    (z : Counts) (hz : admissible n z) (x y v : Int)
    (h0 : moment z 0=2*x) (h1 : moment z 1=2*y)
    (h2 : moment z 2=2*v) (h3 : moment z 3=0) :
    (x+y+v)%2=1 := by
  obtain ⟨w,hw,hpat⟩ := hbad
  apply pure_tetra_moments z w hw _ _ x y v h0 h1 h2 h3
  · intro p hp
    have hh := hpat p
    simp [hp] at hh
    have hb := abs_le.mp (hz p).1
    omega
  · intro p hp
    have hh := hpat p
    simp [hp] at hh
    exact (hz p).2.trans hh

def doubledTarget (x y z : Int) : Score := fun j =>
  if j=0 then 2*x else if j=1 then 2*y else if j=2 then 2*z else 0

theorem inaccessible_witness (xs : List (Fin 8)) (x y z : Int)
    (h0 : signed (xs.map cubeScore) 0=0)
    (hh : signed (xs.map cubeScore) (doubledTarget x y z) ≠ 0) :
    ∃ w, admissible (multiplicities xs) w ∧ moment w=doubledTarget x y z ∧
      pureTetra (multiplicities xs) := by
  obtain ⟨w,hw,hm⟩ := (signed_positive_iff xs (doubledTarget x y z)).mp
    (Nat.pos_of_ne_zero hh)
  have he (j : Fin 4) : moment (multiplicities xs) j % 2 = 0 := by
    rw [moments_mod_two _ _ hw,congrFun hm j]
    unfold doubledTarget
    split <;> omega
  have hbad : pureTetra (multiplicities xs) := by
    by_contra hb
    obtain ⟨v,hv,hs⟩ := (centre_feasibility_classification _ (multiplicities_nonneg xs) he).mpr hb
    have hs0 : moment v=0 := funext hs
    have hp0 := (signed_positive_iff xs 0).mpr ⟨v,hv,hs0⟩
    omega
  exact ⟨w,hw,hm,hbad⟩

theorem inaccessible_even_vanishing (xs : List (Fin 8)) (x y z : Int)
    (hp : (x+y+z)%2=0) (h0 : signed (xs.map cubeScore) 0=0) :
    signed (xs.map cubeScore) (doubledTarget x y z) = 0 := by
  by_contra hh
  obtain ⟨w,hw,hm,hbad⟩ := inaccessible_witness xs x y z h0 hh
  have h := pure_tetra_vanishing _ hbad w hw x y z
    (by simpa [doubledTarget] using congrFun hm 0)
    (by simpa [doubledTarget] using congrFun hm 1)
    (by simpa [doubledTarget] using congrFun hm 2)
    (by simpa [doubledTarget] using congrFun hm 3)
  omega

theorem proper_right_member (xs : List Score) (pr : List Score × List Score)
    (hp : pr ∈ properPartitions xs) (a : Score) (ha : a ∈ pr.2) : a ∈ xs := by
  induction xs generalizing pr with
  | nil => simp [properPartitions] at hp
  | cons b xs ih =>
    cases xs with
    | nil => simp [properPartitions] at hp
    | cons c ys =>
      simp only [properPartitions,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,
        or_false] at hp
      rcases hp with h | h
      · rcases h with ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩
        · exact List.mem_cons_of_mem _ (ih q hq ha)
        · rcases List.mem_cons.mp ha with h | h
          · exact List.mem_cons.mpr (Or.inl h)
          · exact List.mem_cons_of_mem _ (ih q hq h)
      · rcases h with rfl | rfl
        · exact List.mem_cons_of_mem _ ha
        · exact List.mem_cons.mpr (Or.inl (List.mem_singleton.mp ha))

theorem cube_list_witness (xs : List Score)
    (h : ∀ a ∈ xs, ∃ p, a=cubeScore p) : ∃ ys : List (Fin 8), xs=ys.map cubeScore := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons a xs ih =>
    obtain ⟨p,hp⟩ := h a (by simp)
    obtain ⟨ys,hy⟩ := ih (fun q hq => h q (by simp [hq]))
    exact ⟨p::ys,by simp [hp,hy]⟩

/-- Strict central maximum for all nonzero even-sum displacements on the cube. -/
theorem strict_even_cube (xs : List (Fin 8)) (x y z : Int)
    (hn : x≠0 ∨ y≠0 ∨ z≠0) (hp : (x+y+z)%2=0)
    (h0 : 0<signed (xs.map cubeScore) 0) :
    signed (xs.map cubeScore) (doubledTarget x y z) < signed (xs.map cubeScore) 0 := by
  let K := fun xs : List Score => ∀ a ∈ xs, ∃ p, a=cubeScore p
  have hne : doubledTarget x y z≠0 := by
    intro h
    have h1 := congrFun h 0
    have h2 := congrFun h 1
    have h3 := congrFun h 2
    norm_num [doubledTarget] at h1 h2 h3
    omega
  apply strict_by_residuals K _ hne _ _ _ _ h0
  · intro as ha pr hpr a h
    exact ha a (proper_right_member as pr hpr a h)
  · intro as ha pr hpr _ hz
    obtain ⟨rs,hr⟩ := cube_list_witness pr.2 (fun a h => ha a (proper_right_member as pr hpr a h))
    rw [hr] at hz ⊢
    exact inaccessible_even_vanishing rs x y z hp hz
  · intro a ha
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨p,rfl⟩

#print axioms signed_positive_iff
#print axioms inaccessible_even_vanishing
#print axioms strict_even_cube


def chargedEven (n : Counts) (x y z : Int) : Prop :=
  |x+y+z|≤n 0 ∧ |x+y-z|≤n 3 ∧ |x-y+z|≤n 5 ∧ |-x+y+z|≤n 6
def chargedOdd (n : Counts) (x y z : Int) : Prop :=
  |x+y+z|≤n 7 ∧ |-x-y+z|≤n 4 ∧ |-x+y-z|≤n 2 ∧ |x-y-z|≤n 1
def charged (n : Counts) (x y z : Int) : Prop := chargedEven n x y z ∨ chargedOdd n x y z

theorem charged_mono (n m : Counts) (hn : ∀ i, n i≤m i) (x y z : Int) :
    charged n x y z → charged m x y z := by
  rintro (⟨a,b,c,d⟩ | ⟨a,b,c,d⟩)
  · exact Or.inl ⟨le_trans a (hn 0),le_trans b (hn 3),le_trans c (hn 5),le_trans d (hn 6)⟩
  · exact Or.inr ⟨le_trans a (hn 7),le_trans b (hn 4),le_trans c (hn 2),le_trans d (hn 1)⟩

theorem pure_tetra_charged (n w : Counts) (x y z : Int)
    (ht : pureTetra n) (hw : admissible n w) (hm : moment w=doubledTarget x y z) :
    charged n x y z := by
  obtain ⟨mask,hmask,hpat⟩ := ht
  have out (i : Fin 8) (h : bit mask.val i.val=0) : w i=0 := by
    have hs := hpat i
    simp [h] at hs
    have hb := abs_le.mp (hw i).1
    omega
  have h0 := congrFun hm 0; have h1 := congrFun hm 1
  have h2 := congrFun hm 2; have h3 := congrFun hm 3
  rcases tetra_mask_cases mask hmask with h | h
  · have w1 := out 1 (by rw [h]; decide)
    have w2 := out 2 (by rw [h]; decide)
    have w4 := out 4 (by rw [h]; decide)
    have w7 := out 7 (by rw [h]; decide)
    norm_num [moment,doubledTarget,w1,w2,w4,w7] at h0 h1 h2 h3
    have ha : w 0=-(x+y+z) := by omega
    have hb : w 3=x+y-z := by omega
    have hc : w 5=x-y+z := by omega
    have hd : w 6= -x+y+z := by omega
    have hab := (hw 0).1
    rw [ha,abs_neg] at hab
    exact Or.inl ⟨hab,by simpa [hb] using (hw 3).1,
      by simpa [hc] using (hw 5).1,by simpa [hd] using (hw 6).1⟩
  · have w0 := out 0 (by rw [h]; decide)
    have w3 := out 3 (by rw [h]; decide)
    have w5 := out 5 (by rw [h]; decide)
    have w6 := out 6 (by rw [h]; decide)
    norm_num [moment,doubledTarget,w0,w3,w5,w6] at h0 h1 h2 h3
    have ha : w 7=x+y+z := by omega
    have hb : w 4= -x-y+z := by omega
    have hc : w 2= -x+y-z := by omega
    have hd : w 1=x-y-z := by omega
    exact Or.inr ⟨by simpa [ha] using (hw 7).1,by simpa [hb] using (hw 4).1,
      by simpa [hc] using (hw 2).1,by simpa [hd] using (hw 1).1⟩

theorem properPartitions_map (f : α → β) (xs : List α) :
    properPartitions (xs.map f) =
      (properPartitions xs).map (fun q => (q.1.map f,q.2.map f)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b ys =>
      simp only [List.map_cons, properPartitions, List.map_append]
      simp only [List.map_cons] at ih
      rw [ih]
      simp only [List.map_map,Function.comp_def,List.map_cons,List.map_nil]

theorem proper_counts_right (xs : List (Fin 8)) (pr : List (Fin 8) × List (Fin 8))
    (h : pr ∈ properPartitions xs) (i : Fin 8) : multiplicities pr.2 i≤multiplicities xs i := by
  induction xs generalizing pr with
  | nil => simp [properPartitions] at h
  | cons a xs ih =>
    cases xs with
    | nil => simp [properPartitions] at h
    | cons b ys =>
      simp only [properPartitions,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,
        or_false] at h
      have hpos : 0≤unitProfile a i := by unfold unitProfile; split <;> omega
      rcases h with h | h
      · rcases h with ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩
        · have hs := ih q hq
          simp only [multiplicities,Pi.add_apply] at *
          omega
        · have hs := ih q hq
          simp only [multiplicities,Pi.add_apply] at *
          omega
      · rcases h with rfl | rfl
        · simp only [multiplicities,Pi.add_apply]
          omega
        · have hn := multiplicities_nonneg (b::ys) i
          simp only [multiplicities,Pi.add_apply,Pi.zero_apply] at *
          omega

/-- The threshold theorem on arbitrary finite lists of cube profiles. -/
theorem strict_if_no_loaded_tetra (xs : List (Fin 8)) (x y z : Int)
    (hn : x≠0 ∨ y≠0 ∨ z≠0) (ht : ¬ charged (multiplicities xs) x y z)
    (h0 : 0<signed (xs.map cubeScore) 0) :
    signed (xs.map cubeScore) (doubledTarget x y z) < signed (xs.map cubeScore) 0 := by
  let K := fun as : List Score => ∃ bs : List (Fin 8), as=bs.map cubeScore ∧
    ∀ i, multiplicities bs i≤multiplicities xs i
  have hne : doubledTarget x y z≠0 := by
    intro h
    have h1 := congrFun h 0
    have h2 := congrFun h 1
    have h3 := congrFun h 2
    norm_num [doubledTarget] at h1 h2 h3
    omega
  apply strict_by_residuals K _ hne _ _ _ _ h0
  · rintro as ⟨ys,rfl,hy⟩ pr hp
    rw [properPartitions_map] at hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact ⟨q.2,rfl,fun i => le_trans (proper_counts_right ys q hq i) (hy i)⟩
  · rintro as ⟨ys,rfl,hy⟩ pr hp _ hzero
    rw [properPartitions_map] at hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    by_contra hpos
    obtain ⟨w,hw,hm,hbad⟩ := inaccessible_witness q.2 x y z hzero hpos
    exact ht (charged_mono _ _ (fun i => le_trans (proper_counts_right ys q hq i) (hy i))
      x y z (pure_tetra_charged _ _ x y z hbad hw hm))
  · exact ⟨xs,rfl,fun _ => le_rfl⟩

#print axioms pure_tetra_charged
#print axioms strict_if_no_loaded_tetra

end
end CentralFibre016


namespace CentralFibre026

open CentralFibre016

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

abbrev Cube := List (Fin 8)

def fibre (xs : Cube) (v : Score) : Nat :=
  signed (xs.map cubeScore) v

def tetraSupported (xs : Cube) : Prop :=
  ∃ mask : Fin 256, tetraWords.contains mask.val ∧
    ∀ p : Fin 8, bit mask.val p.val = 0 → multiplicities xs p = 0

theorem support_of_pure {xs : Cube} (h : pureTetra (multiplicities xs)) :
    tetraSupported xs := by
  obtain ⟨mask, hm, hn⟩ := h
  refine ⟨mask, hm, ?_⟩
  intro p hp
  simpa [hp] using hn p

def tetraTotal (xs : Cube) (v : Score) : Nat :=
  sumN (properPartitions xs) fun pr =>
    if tetraSupported pr.2 then fibre pr.1 0 * fibre pr.2 v else 0

def remainingTotal (xs : Cube) (v : Score) : Nat :=
  sumN (properPartitions xs) fun pr =>
    if tetraSupported pr.2 then 0 else fibre pr.1 0 * fibre pr.2 v

theorem properTotal_split (xs : Cube) (v : Score) :
    properTotal (xs.map cubeScore) v = tetraTotal xs v + remainingTotal xs v := by
  unfold properTotal tetraTotal remainingTotal
  rw [properPartitions_map, sumN_map, ← sumN_add]
  congr 1
  funext pr
  by_cases h : tetraSupported pr.2 <;> simp [h, fibre]

def ExactCompensation : Prop :=
  ∀ (xs : Cube) (x y z : Int), 0 < fibre xs 0 → (x+y+z)%2=1 →
    tetraTotal xs (doubledTarget x y z) ≤ fibre xs 0 + tetraTotal xs 0

def ThetaOne : Prop :=
  ∀ xs : Cube, 0 < fibre xs 0 →
    tetraTotal xs (doubledTarget 1 0 0) ≤ fibre xs 0 + tetraTotal xs 0

def TetraMonotonicity : Prop :=
  ∀ (xs : Cube) (x y z : Int), 0 < fibre xs 0 → (x+y+z)%2=1 →
    tetraTotal xs (doubledTarget x y z) ≤ tetraTotal xs (doubledTarget 1 0 0)

theorem odd_from_exact_compensation (budget : ExactCompensation)
    (xs : Cube) (x y z : Int) (hpar : (x+y+z)%2=1) (h0 : 0 < fibre xs 0) :
    fibre xs (doubledTarget x y z) ≤ fibre xs 0 := by
  let v := doubledTarget x y z
  change fibre xs v ≤ fibre xs 0
  have hv : v ≠ 0 := by
    intro h
    have h1 := congrFun h 0
    have h2 := congrFun h 1
    have h3 := congrFun h 2
    norm_num [v, doubledTarget] at h1 h2 h3
    omega
  by_cases he : xs = []
  · subst xs
    simp [fibre, v, signed, hv]
  have hn : xs.map cubeScore ≠ [] := by simpa using he
  have hRest : remainingTotal xs v ≤ remainingTotal xs 0 := by
    unfold remainingTotal
    apply sumN_mono
    intro pr hpr
    by_cases hT : tetraSupported pr.2
    · simp [hT]
    simp only [hT, if_false]
    apply Nat.mul_le_mul_left
    by_cases hz : fibre pr.2 0 = 0
    · have hvanish : fibre pr.2 v = 0 := by
        by_contra hb
        obtain ⟨_, _, _, hpure⟩ := inaccessible_witness pr.2 x y z hz hb
        exact hT (support_of_pure hpure)
      rw [hvanish, hz]
    · exact odd_from_exact_compensation budget pr.2 x y z hpar (by omega)
  have hBudget := budget xs x y z h0 hpar
  have hIdentity := deficit_labelled (xs.map cubeScore) hn v hv
  rw [properTotal_split, properTotal_split] at hIdentity
  change ((fibre xs 0 : Int)-(fibre xs v : Int)) *
      ((fibre xs 0 : Int)+(fibre xs v : Int)-1) =
        (fibre xs 0 : Int) + ((tetraTotal xs 0 + remainingTotal xs 0 : Nat) : Int)
          - ((tetraTotal xs v + remainingTotal xs v : Nat) : Int) at hIdentity
  by_contra hh
  have hneg : (fibre xs 0 : Int) - (fibre xs v : Int) < 0 := by omega
  have hpos : 0 < (fibre xs 0 : Int) + (fibre xs v : Int)-1 := by omega
  have hprod := mul_neg_of_neg_of_pos hneg hpos
  change tetraTotal xs v ≤ fibre xs 0 + tetraTotal xs 0 at hBudget
  omega
termination_by xs.length
decreasing_by
  have hm : (pr.1.map cubeScore, pr.2.map cubeScore) ∈ properPartitions (xs.map cubeScore) := by
    rw [properPartitions_map]
    exact List.mem_map.mpr ⟨pr, hpr, rfl⟩
  simpa using proper_right_shorter (xs.map cubeScore) _ hm

theorem cf3_from_exact_compensation (budget : ExactCompensation)
    (xs : Cube) (x y z : Int) (h0 : 0 < fibre xs 0) :
    fibre xs (doubledTarget x y z) ≤ fibre xs 0 := by
  by_cases he : (x+y+z)%2=0
  · by_cases hz : x≠0 ∨ y≠0 ∨ z≠0
    · exact Nat.le_of_lt (strict_even_cube xs x y z hz he h0)
    · have hxyz : x=0 ∧ y=0 ∧ z=0 := by omega
      obtain ⟨rfl,rfl,rfl⟩ := hxyz
      have ht : doubledTarget 0 0 0 = 0 := by
        ext i
        simp [doubledTarget]
      rw [ht]
  · exact odd_from_exact_compensation budget xs x y z (by omega) h0

theorem cf3_from_theta_one_and_monotonicity
    (theta : ThetaOne) (mono : TetraMonotonicity)
    (xs : Cube) (x y z : Int) (h0 : 0 < fibre xs 0) :
    fibre xs (doubledTarget x y z) ≤ fibre xs 0 := by
  apply cf3_from_exact_compensation _ xs x y z h0
  intro a i j k hc hodd
  exact le_trans (mono a i j k hc hodd) (theta a hc)

theorem tetraSupported_odd_vanishing (xs : Cube) (x y z : Int)
    (ht : tetraSupported xs) (ho : (x+y+z)%2=1) (hc : 0 < fibre xs 0) :
    fibre xs (doubledTarget x y z) = 0 := by
  by_contra hn
  obtain ⟨mask, hm, hs⟩ := ht
  obtain ⟨central, hcentral, hm0⟩ := (signed_positive_iff xs 0).mp hc
  obtain ⟨shifted, hshifted, hm1⟩ :=
    (signed_positive_iff xs (doubledTarget x y z)).mp (Nat.pos_of_ne_zero hn)
  have out (w : Counts) (hw : admissible (multiplicities xs) w)
      (p : Fin 8) (hp : bit mask.val p.val = 0) : w p = 0 := by
    have hh := abs_le.mp (hw p).1
    have hzero := hs p hp
    omega
  have mismatch (p : Fin 8) : central p % 2 = shifted p % 2 :=
    (hcentral p).2.trans (hshifted p).2.symm
  have momentC (j : Fin 4) := congrFun hm0 j
  have momentS (j : Fin 4) := congrFun hm1 j
  rcases tetra_mask_cases mask hm with he | hoMask
  · have c1 := out central hcentral 1 (by rw [he]; decide)
    have c2 := out central hcentral 2 (by rw [he]; decide)
    have c4 := out central hcentral 4 (by rw [he]; decide)
    have c7 := out central hcentral 7 (by rw [he]; decide)
    have s1 := out shifted hshifted 1 (by rw [he]; decide)
    have s2 := out shifted hshifted 2 (by rw [he]; decide)
    have s4 := out shifted hshifted 4 (by rw [he]; decide)
    have s7 := out shifted hshifted 7 (by rw [he]; decide)
    have c0 := momentC 0; have cA := momentC 1
    have cB := momentC 2; have cC := momentC 3
    have s0 := momentS 0; have sA := momentS 1
    have sB := momentS 2; have sC := momentS 3
    norm_num [moment,c1,c2,c4,c7,Pi.zero_apply] at c0 cA cB cC
    norm_num [moment,doubledTarget,s1,s2,s4,s7] at s0 sA sB sC
    have hh := mismatch 0
    omega
  · have c0 := out central hcentral 0 (by rw [hoMask]; decide)
    have c3 := out central hcentral 3 (by rw [hoMask]; decide)
    have c5 := out central hcentral 5 (by rw [hoMask]; decide)
    have c6 := out central hcentral 6 (by rw [hoMask]; decide)
    have s0 := out shifted hshifted 0 (by rw [hoMask]; decide)
    have s3 := out shifted hshifted 3 (by rw [hoMask]; decide)
    have s5 := out shifted hshifted 5 (by rw [hoMask]; decide)
    have s6 := out shifted hshifted 6 (by rw [hoMask]; decide)
    have cA := momentC 0; have cB := momentC 1
    have cC := momentC 2; have cD := momentC 3
    have sA := momentS 0; have sB := momentS 1
    have sC := momentS 2; have sD := momentS 3
    norm_num [moment,c0,c3,c5,c6,Pi.zero_apply] at cA cB cC cD
    norm_num [moment,doubledTarget,s0,s3,s5,s6] at sA sB sC sD
    have hh := mismatch 7
    omega

def negativeTotal (xs : Cube) (v : Score) : Nat :=
  sumN (properPartitions xs) fun pr =>
    if fibre pr.2 0 = 0 then fibre pr.1 0 * fibre pr.2 v else 0

theorem tetraTotal_odd_eq_negative (xs : Cube) (x y z : Int) (ho : (x+y+z)%2=1) :
    tetraTotal xs (doubledTarget x y z) = negativeTotal xs (doubledTarget x y z) := by
  unfold tetraTotal negativeTotal
  congr 1
  funext pr
  by_cases ht : tetraSupported pr.2 <;> by_cases hc : fibre pr.2 0 = 0
  · simp [ht,hc]
  · have hv := tetraSupported_odd_vanishing pr.2 x y z ht ho (by omega)
    simp [ht,hc,hv]
  · have hv : fibre pr.2 (doubledTarget x y z) = 0 := by
      by_contra hn
      obtain ⟨_,_,_,hpure⟩ := inaccessible_witness pr.2 x y z hc hn
      exact ht (support_of_pure hpure)
    simp [ht,hc,hv]
  · simp [ht,hc]


def sumZ (xs : List α) (f : α → Int) : Int := (xs.map f).sum

theorem square_decomposition (xs : List α) (weight a b : α → Int) :
    2 * sumZ xs (fun x => weight x * (a x * b x)) +
        sumZ xs (fun x => weight x * ((a x-b x)*(a x-b x))) =
      sumZ xs (fun x => weight x * (a x*a x)) +
        sumZ xs (fun x => weight x * (b x*b x)) := by
  induction xs with
  | nil => simp [sumZ]
  | cons x ys ih =>
    simp only [sumZ,List.map_cons,List.sum_cons] at *
    grind

theorem balanced_ratio_numerator (p q s i : Int)
    (hpq : p ≤ q) (hs : 0 ≤ s) (hi : 0 ≤ i) :
    (p - i*s + i*i)*(q + i*s + i*i) ≤ (q - i*s + i*i)*(p + i*s + i*i) := by
  have h := mul_nonneg (mul_nonneg (show 0 ≤ 2*i by omega) hs) (show 0 ≤ q-p by omega)
  grind

theorem radial_factor_numerator (m x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (m-x-y)*(m+x)*(m+y) ≤ (m-x)*(m-y)*(m+x+y) := by
  have h := mul_nonneg (mul_nonneg (show 0 ≤ 2*x by omega) hy) (show 0 ≤ x+y by omega)
  grind

theorem normal_norm (x y z : Int) :
    (x+y+z)^2 + (x+y-z)^2 +(x-y+z)^2 +(-x+y+z)^2 =
      4*(x^2+y^2+z^2) := by grind

#print axioms support_of_pure
#print axioms properTotal_split
#print axioms odd_from_exact_compensation
#print axioms cf3_from_exact_compensation
#print axioms cf3_from_theta_one_and_monotonicity
#print axioms tetraSupported_odd_vanishing
#print axioms tetraTotal_odd_eq_negative
#print axioms square_decomposition
#print axioms balanced_ratio_numerator
#print axioms radial_factor_numerator
#print axioms normal_norm

end
end CentralFibre026


namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

/-- Evaluation over the choices of signs of a finite list of labelled scores. -/
def shiftSum {M : Type} [Add M] (g : Score → M) : List Score → Score → M
  | [], t => g t
  | a::xs, t => shiftSum g xs (t-a) + shiftSum g xs (t+a)

theorem shiftSum_add {M : Type} [AddCommSemigroup M] (g h : Score → M)
    (xs : List Score) (t : Score) :
    shiftSum (fun u => g u + h u) xs t = shiftSum g xs t + shiftSum h xs t := by
  induction xs generalizing t with
  | nil => rfl
  | cons a xs ih => simp only [shiftSum, ih]; ac_rfl

theorem shiftSum_sub (g h : Score → Int) (xs : List Score) (t : Score) :
    shiftSum (fun u => g u - h u) xs t = shiftSum g xs t - shiftSum h xs t := by
  induction xs generalizing t with
  | nil => rfl
  | cons a xs ih => simp only [shiftSum, ih]; omega

theorem shiftSum_double (g : Score → Int) (xs : List Score) (t : Score) :
    shiftSum (fun u => 2 * g u) xs t = 2 * shiftSum g xs t := by
  induction xs generalizing t with
  | nil => rfl
  | cons a xs ih => simp only [shiftSum, ih]; omega

theorem shiftSum_cast (g : Score → Nat) (xs : List Score) (t : Score) :
    ((shiftSum g xs t : Nat) : Int) = shiftSum (fun u => (g u : Int)) xs t := by
  induction xs generalizing t with
  | nil => rfl
  | cons a xs ih => simp only [shiftSum, Nat.cast_add, ih]

theorem shiftSum_nonneg (g : Score → Int) (h : ∀ t, 0 ≤ g t)
    (xs : List Score) (t : Score) : 0 ≤ shiftSum g xs t := by
  induction xs generalizing t with
  | nil => exact h t
  | cons a xs ih => exact Int.add_nonneg (ih (t-a)) (ih (t+a))

theorem shiftSum_neg {M : Type} [AddCommSemigroup M] (g : Score → M)
    (xs : List Score) (t : Score) :
    shiftSum (fun u => g (-u)) xs t = shiftSum g xs (-t) := by
  induction xs generalizing t with
  | nil => rfl
  | cons a xs ih =>
    simp only [shiftSum, ih, neg_sub, neg_add_rev]
    rw [show a - t = -t + a by ext i; change a i - t i = -t i + a i; omega,
        show -a + -t = -t - a by ext i; change -a i + -t i = -t i - a i; omega,
        add_comm]

/-- Labelled recombination when differences are allowed only on `inside`.
Every outside occurrence is placed in the common part. -/
def restricted (outside inside : List Score) (u v : Score) : Nat :=
  sumN (partitions inside) (fun pr => signed (outside ++ pr.1) u * signed pr.2 v)

theorem restricted_labelled (outside inside : List Score) (u v : Score) :
    restricted outside inside u v =
      shiftSum (fun t => signed inside (t+v) * signed inside (t-v)) outside u := by
  induction outside generalizing u with
  | nil =>
    simpa only [restricted, List.nil_append, shiftSum, ← splitCount_partitions] using
      (rotated_product inside u v).symm
  | cons a xs ih =>
    simp only [restricted, List.cons_append, signed, Nat.add_mul, sumN_add, shiftSum]
    rw [← ih (u-a), ← ih (u+a)]
    rfl

private theorem int_square_nonneg (x : Int) : 0 ≤ x*x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by omega
    have he : (-x)*(-x) = x*x := by grind
    exact he ▸ Int.mul_nonneg hnx hnx

/-- The nonnegative square term in K43, without grouping by multiplicities. -/
def varianceTwice (outside inside : List Score) (v : Score) : Int :=
  shiftSum (fun t => let d := (signed inside (t+v) : Int) - (signed inside (t-v) : Int); d*d) outside 0

theorem varianceTwice_nonneg (outside inside : List Score) (v : Score) :
    0 ≤ varianceTwice outside inside v :=
  shiftSum_nonneg _ (fun _ => int_square_nonneg _) _ _

/-- The two swapped arguments give the square average and the cross term. -/
theorem restricted_variance (outside inside : List Score) (v : Score) :
    2 * ((restricted outside inside v 0 : Int) - (restricted outside inside 0 v : Int)) =
      varianceTwice outside inside v := by
  let a : Score → Int := fun t => signed inside (t+v)
  let b : Score → Int := fun t => signed inside (t-v)
  let sa := shiftSum (fun t => a t*a t) outside 0
  let sb := shiftSum (fun t => b t*b t) outside 0
  let sc := shiftSum (fun t => a t*b t) outside 0
  have hsym (t : Score) : b t = a (-t) := by
    change (signed inside (t-v) : Int) = signed inside (-t+v)
    rw [show -t+v = -(t-v) by ext i; change -t i+v i = -(t i-v i); omega,
      signed_complement]
  have hs : sb = sa := by
    unfold sb sa
    simp only [hsym]
    simpa only [neg_zero] using shiftSum_neg (fun t => a t*a t) outside 0
  have translate (g : Score → Int) (xs : List Score) (u t : Score) :
      shiftSum (fun w => g (w+t)) xs u = shiftSum g xs (u+t) := by
    induction xs generalizing u with
    | nil => rfl
    | cons x xs ih =>
      simp only [shiftSum, ih]
      rw [show u-x+t = u+t-x by ext i; change u i-x i+t i = u i+t i-x i; omega,
          show u+x+t = u+t+x by ext i; change u i+x i+t i = u i+t i+x i; omega]
  have hv : (restricted outside inside v 0 : Int) = sa := by
    rw [restricted_labelled, shiftSum_cast]
    simp only [add_zero, sub_zero, Nat.cast_mul]
    simpa only [sa, a, zero_add] using
      (translate (fun t => (signed inside t : Int)*signed inside t) outside 0 v).symm
  have hcross : (restricted outside inside 0 v : Int) = sc := by
    rw [restricted_labelled, shiftSum_cast]
    simp [sc, a, b]
  have hsq : varianceTwice outside inside v = sa + sb - 2*sc := by
    unfold varianceTwice
    change shiftSum (fun t => (a t-b t)*(a t-b t)) outside 0 = _
    have he : (fun t => (a t-b t)*(a t-b t)) =
        (fun t => (a t*a t + b t*b t) - 2*(a t*b t)) := by
      funext t
      grind
    rw [he, shiftSum_sub, shiftSum_add, shiftSum_double]
  omega

/-- Cauchy–Schwarz for a finite collection of paired occupation weights. -/
theorem cauchy_labelled {α : Type} (xs : List α) (f g : α → Int) :
    sumZ xs (fun x => f x * g x) ^ 2 ≤
      sumZ xs (fun x => f x * f x) * sumZ xs (fun x => g x * g x) := by
  have debt (ys : List α) (a b : Int) :
      0 ≤ a*a*sumZ ys (fun y => g y*g y) + b*b*sumZ ys (fun y => f y*f y)
         - 2*a*b*sumZ ys (fun y => f y*g y) := by
    induction ys with
    | nil => simp [sumZ]
    | cons y ys ih =>
      simp only [sumZ, List.map_cons, List.sum_cons] at *
      have hn := int_square_nonneg (a*g y-b*f y)
      have h := Int.add_nonneg ih hn
      convert h using 1; grind
  induction xs with
  | nil => simp [sumZ]
  | cons x xs ih =>
    have hd := debt xs (f x) (g x)
    have hi : 0 ≤ sumZ xs (fun x => f x*f x) * sumZ xs (fun x => g x*g x)
        - sumZ xs (fun x => f x*g x)^2 := by omega
    have hp := Int.add_nonneg hi hd
    apply Int.le_of_sub_nonneg
    simp only [sumZ, List.map_cons, List.sum_cons] at *
    convert hp using 1; grind

def pascal : Nat → List Nat
  | 0 => [1]
  | n+1 => let r := pascal n; List.zipWith Nat.add (0 :: r) (r ++ [0])

def binom (n k : Nat) : Nat := (pascal n)[k]?.getD 0

def concentrationProduct (a b c d : Nat) : Nat × Nat :=
  (binom (2*a) a * binom (2*b) b * binom (2*c) c * binom (2*d) d,
   (binom a (a/2) * binom b (b/2) * binom c (c/2) * binom d (d/2))^2)

theorem small_tetrahedral_products :
    let x := concentrationProduct 1 1 2 2
    let y := concentrationProduct 1 3 2 2
    let z := concentrationProduct 1 1 2 4
    (0 < x.2 ∧ x.1 = 9*x.2) ∧ (0 < y.2 ∧ y.1 = 10*y.2) ∧ (0 < z.2 ∧ 3*z.1 = 35*z.2) := by decide
theorem strict_small_mixed (f h : Int) (hh : 0 < h)
    (hC : 9*(f*f) ≤ 1225*(h*h)) : f < 12*h := by
  by_contra hn
  have h1 : 0 ≤ f-12*h := by omega
  have h2 : 0 ≤ f+12*h := by omega
  have h3 := Int.mul_nonneg h1 h2
  have h4 : 0 < h*h := Int.mul_pos hh hh
  have he : (f-12*h)*(f+12*h) = f*f - 144*(h*h) := by grind
  omega

#print axioms restricted_labelled
#print axioms varianceTwice_nonneg
#print axioms restricted_variance
#print axioms cauchy_labelled
#print axioms small_tetrahedral_products
#print axioms strict_small_mixed
/-- The two labelled partition lists multiply, with all multiplicities retained. -/
theorem partitions_append_sum (xs ys : List Score) (g : List Score × List Score → Nat) :
    sumN (partitions (xs ++ ys)) g =
      sumN (partitions xs) (fun p => sumN (partitions ys) (fun q => g (p.1 ++ q.1, p.2 ++ q.2))) := by
  induction xs generalizing g with
  | nil => simp [partitions, sumN]
  | cons a xs ih =>
    simp only [List.cons_append, partitions, sumN_append, sumN_map]
    rw [ih, ih]

/-- Exact extraction of the empty-difference term from a restricted sum. -/
theorem restricted_endpoints (outside inside : List Score) (hn : inside ≠ []) (u v : Score) :
    restricted outside inside u v =
      signed (outside++inside) u * signed [] v + signed outside u * signed inside v +
      sumN (properPartitions inside) (fun pr => signed (outside++pr.1) u * signed pr.2 v) := by
  unfold restricted
  rw [partition_endpoints inside hn]
  simp

/-- A target of the model with half-cardinality and positive fibre is an even score
when the same configuration has an accessible centre. -/
theorem half_cardinality_target (xs : Cube) (v : Score)
    (hc : 0 < fibre xs 0) (hv : 0 < fibre xs v) (hn : v 3 = 0) :
    v = doubledTarget (v 0 / 2) (v 1 / 2) (v 2 / 2) := by
  obtain ⟨a, ha, hma⟩ := (signed_positive_iff xs 0).mp hc
  obtain ⟨b, hb, hmb⟩ := (signed_positive_iff xs v).mp hv
  have parity (j : Fin 4) : v j % 2 = 0 := by
    have h₁ := moments_mod_two (multiplicities xs) a ha j
    have h₂ := moments_mod_two (multiplicities xs) b hb j
    rw [congrFun hma j, Pi.zero_apply] at h₁
    rw [congrFun hmb j] at h₂
    omega
  ext j
  rcases finFour j with rfl | rfl | rfl | rfl
  · have h := parity 0
    change v 0 = doubledTarget (v 0 / 2) (v 1 / 2) (v 2 / 2) 0
    simp [doubledTarget]
    omega
  · have h := parity 1
    change v 1 = doubledTarget (v 0 / 2) (v 1 / 2) (v 2 / 2) 1
    norm_num [doubledTarget]
    omega
  · have h := parity 2
    change v 2 = doubledTarget (v 0 / 2) (v 1 / 2) (v 2 / 2) 2
    norm_num [doubledTarget]
    omega
  · simpa [doubledTarget] using hn

theorem arbitrary_target_from_exact_compensation (budget : ExactCompensation)
    (xs : Cube) (v : Score) (hc : 0 < fibre xs 0) (hn : v 3 = 0) :
    fibre xs v ≤ fibre xs 0 := by
  by_cases hv : 0 < fibre xs v
  · rw [half_cardinality_target xs v hc hv hn]
    exact cf3_from_exact_compensation budget xs _ _ _ hc
  · omega

#print axioms partitions_append_sum
#print axioms restricted_endpoints
#print axioms half_cardinality_target
#print axioms arbitrary_target_from_exact_compensation
/-- The nonzero, non-tetrahedral parity words have two distinct opposite modes. -/
theorem modal_opposites (n : Counts) (hn : ∀ p, 0 ≤ n p)
    (he : evenWord (parityBits n) && !(tetraWords.contains (parityBits n)))
    (ho : ∃ p, n p % 2 = 1) :
    ∃ z : Counts, admissible n z ∧ admissible n (-z) ∧
      moment z = 0 ∧ moment (-z) = 0 ∧ z ≠ -z ∧ ∀ p, |z p| ≤ n p % 2 := by
  let w : Fin 256 := ⟨parityBits n, parityBits_lt n⟩
  let z := regularDeviation w.val
  have ⟨hd, hm⟩ := regular_deviation_certificate w he
  have hmod (p : Fin 8) : z p % 2 = n p % 2 := (hd p).2.trans (parityBits_at n p)
  have hab (p : Fin 8) : |z p| ≤ n p % 2 := (parityBits_at n p) ▸ (hd p).1
  have hmoment : moment z = 0 := funext hm
  refine ⟨z, ?_, ?_, hmoment, ?_, ?_, hab⟩
  · intro p
    have hb := hab p
    have hp := hn p
    exact ⟨by omega, hmod p⟩
  · intro p
    have hb := hab p
    have hp := hn p
    have hm := hmod p
    change |-(z p)| ≤ n p ∧ (-(z p)) % 2 = n p % 2
    rw [abs_neg]
    omega
  · rw [← zero_sub z, moment_sub, moment_zero, hmoment, sub_zero]
  · obtain ⟨p,hp⟩ := ho
    intro eq
    have h := congrFun eq p
    change z p = -(z p) at h
    have hm := hmod p
    omega

def f4SignMask (i : Fin 8) : Nat :=
  ([150,153,165,60,195,90,102,105] : List Nat)[i.val]?.getD 0

def f4Deviation (i p : Fin 8) : Int := 2*(bit (f4SignMask i) p.val : Int)-1

set_option maxRecDepth 8192 in
/-- The eight F4 modal deviations, verified as distinct vectors in the cube model. -/
theorem f4_modes_certificate :
    (∀ i : Fin 8, (∀ p : Fin 8, |f4Deviation i p| = 1 ∧ f4Deviation i p % 2 = 1) ∧
      (∀ j : Fin 4, moment (f4Deviation i) j = 0)) ∧
    (∀ i j : Fin 8, i ≠ j → ∃ p : Fin 8, f4Deviation i p ≠ f4Deviation j p) := by decide

#print axioms modal_opposites
#print axioms f4_modes_certificate
/-- The order of the labelled occurrences does not affect a fibre. -/
theorem signed_perm {xs ys : List Score} (h : xs.Perm ys) (t : Score) :
    signed xs t = signed ys t := by
  induction h generalizing t with
  | nil => rfl
  | cons a h ih => simp only [signed, ih]
  | swap a b xs =>
    simp only [signed]
    rw [show t-b-a = t-a-b by ext i; simp only [Pi.sub_apply]; omega,
        show t-b+a = t+a-b by ext i; simp only [Pi.sub_apply, Pi.add_apply]; omega,
        show t+b-a = t-a+b by ext i; simp only [Pi.sub_apply, Pi.add_apply]; omega,
        show t+b+a = t+a+b by ext i; simp only [Pi.add_apply]; omega]
    ac_rfl
  | trans h₁ h₂ ih₁ ih₂ => rw [ih₁, ih₂]

local instance : DecidableEq Score := Classical.decEq _

private theorem sumN_zero (xs : List α) : sumN xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [sumN] using ih

private theorem emptyRight (xs : List Score) (g : List Score → Nat) :
    sumN (partitions xs) (fun p => if p.2 = [] then g p.1 else 0) = g xs := by
  induction xs generalizing g with
  | nil => simp [partitions, sumN]
  | cons a xs ih =>
    simp only [partitions, sumN_append, sumN_map, List.cons_ne_nil, if_false]
    rw [ih (fun l => g (a :: l))]
    rw [sumN_zero, Nat.add_zero]

def withRight (xs : List Score) (g : List Score × List Score → Nat) : Nat :=
  sumN (partitions xs) (fun p => if p.2 = [] then 0 else g p)

private theorem rightSplit (xs : List Score) (g : List Score × List Score → Nat) :
    sumN (partitions xs) g = g (xs, []) + withRight xs g := by
  have he : g = fun p => (if p.2 = [] then g (p.1, []) else 0) + (if p.2 = [] then 0 else g p) := by
    funext p
    by_cases h : p.2 = []
    · rcases p with ⟨l,r⟩
      change r = [] at h
      subst r
      simp
    · simp [h]
  conv_lhs => rw [he]
  rw [sumN_add, emptyRight xs (fun l => g (l, []))]
  rfl

private theorem withRight_add (xs : List Score) (g h : List Score × List Score → Nat) :
    withRight xs (fun x => g x+h x) = withRight xs g + withRight xs h := by
  unfold withRight
  rw [← sumN_add]
  congr 1
  funext p
  by_cases hp : p.2 = [] <;> simp [hp]

/-- Separation of the two single-side contributions and the genuinely mixed ones. -/
theorem partition_four_parts (xs ys : List Score)
    (g : (List Score × List Score) → (List Score × List Score) → Nat) :
    sumN (partitions xs) (fun p => sumN (partitions ys) (g p)) =
      g (xs, []) (ys, []) + withRight ys (g (xs, [])) +
      withRight xs (fun p => g p (ys, [])) + withRight xs (fun p => withRight ys (g p)) := by
  rw [rightSplit xs]
  simp only [rightSplit ys, withRight_add]
  omega

#print axioms signed_perm
#print axioms partition_four_parts
/-- Mixed residuals with both right sides nonempty, including the full residual. -/
def mixedFull (xs ys : List Score) (v : Score) : Nat :=
  withRight xs (fun p => withRight ys (fun q =>
    signed (p.1 ++ q.1) 0 * signed (p.2 ++ q.2) v))

theorem full_recombination_restricted (xs ys : List Score) (v : Score) :
    signed (xs++ys) v * signed (xs++ys) v + signed (xs++ys) 0 * signed [] v =
    restricted xs ys 0 v + restricted ys xs 0 v + mixedFull xs ys v := by
  let g : (List Score × List Score) → (List Score × List Score) → Nat := fun p q =>
    signed (p.1++q.1) 0 * signed (p.2++q.2) v
  have h := recombination_labelled (xs++ys) v
  rw [partitions_append_sum] at h
  change signed (xs++ys) v * signed (xs++ys) v =
    sumN (partitions xs) (fun p => sumN (partitions ys) (g p)) at h
  rw [partition_four_parts] at h
  have hb : g (xs, []) (ys, []) = signed (xs++ys) 0 * signed [] v := rfl
  have hmix : withRight xs (fun p => withRight ys (g p)) = mixedFull xs ys v := rfl
  have h1 : restricted xs ys 0 v = g (xs, []) (ys, []) + withRight ys (g (xs, [])) := by
    change sumN (partitions ys) (fun p => signed (xs ++ p.1) 0 * signed p.2 v) = _
    simpa only [g, List.nil_append] using rightSplit ys (g (xs, []))
  have h2 : restricted ys xs 0 v = g (xs, []) (ys, []) + withRight xs (fun p => g p (ys, [])) := by
    have he : restricted ys xs 0 v = sumN (partitions xs) (fun p => g p (ys, [])) := by
      unfold restricted
      congr 1
      funext p
      change signed (ys ++ p.1) 0 * signed p.2 v = signed (p.1 ++ ys) 0 * signed (p.2 ++ []) v
      rw [List.append_nil, signed_perm List.perm_append_comm 0]
    rw [he, rightSplit]
  omega

/-- Nonempty labelled removals from the selected side. -/
def pureRemoval (outside inside : List Score) (u : Score) : Nat :=
  withRight inside (fun p => signed (outside++p.1) u * signed p.2 0)

theorem restricted_removals (outside inside : List Score) (u : Score) :
    restricted outside inside u 0 = signed (outside++inside) u + pureRemoval outside inside u := by
  unfold restricted
  rw [rightSplit]
  simp [pureRemoval, signed]

def pureDeficit (outside inside : List Score) (v : Score) : Int :=
  (pureRemoval outside inside 0 : Int) - pureRemoval outside inside v

/-- The full mixed deficit with its full-residual endpoint removed. -/
def mixedProperDeficit (xs ys : List Score) (v : Score) : Int :=
  (mixedFull xs ys 0 : Int) - mixedFull xs ys v -
    ((signed (xs++ys) 0 : Int) - signed (xs++ys) v)

/-- Exact labelled K43 before cancelling Q. The entire identity is doubled
so that the square sums and deficits are all integral. -/
theorem k43_labelled (xs ys : List Score) (v : Score) (hv : v ≠ 0) :
    2 * ((signed (xs++ys) 0 : Int) - signed (xs++ys) v) *
      ((signed (xs++ys) 0 : Int) + signed (xs++ys) v - 3) =
    varianceTwice xs ys v + varianceTwice ys xs v +
      2 * (pureDeficit xs ys v + pureDeficit ys xs v + mixedProperDeficit xs ys v - signed (xs++ys) 0) := by
  have he0 : signed [] (0 : Score) = 1 := by simp [signed]
  have hev : signed [] v = 0 := by simp [signed, hv]
  have h0n := full_recombination_restricted xs ys 0
  have hsn := full_recombination_restricted xs ys v
  rw [he0, Nat.mul_one] at h0n
  rw [hev, Nat.mul_zero, Nat.add_zero] at hsn
  have h0 : (signed (xs++ys) 0 : Int) * signed (xs++ys) 0 + signed (xs++ys) 0 =
      (restricted xs ys 0 0 : Int) + restricted ys xs 0 0 + mixedFull xs ys 0 := by exact_mod_cast h0n
  have hs : (signed (xs++ys) v : Int) * signed (xs++ys) v =
      (restricted xs ys 0 v : Int) + restricted ys xs 0 v + mixedFull xs ys v := by exact_mod_cast hsn
  have ha := restricted_variance xs ys v
  have hb := restricted_variance ys xs v
  rw [restricted_removals] at ha hb
  push_cast at ha hb
  have hc : (restricted xs ys 0 0 : Int) = signed (xs++ys) 0 + (pureRemoval xs ys 0 : Int) := by
    exact_mod_cast restricted_removals xs ys 0
  have hd : (restricted ys xs 0 0 : Int) = signed (ys++xs) 0 + (pureRemoval ys xs 0 : Int) := by
    exact_mod_cast restricted_removals ys xs 0
  have hp (t : Score) : signed (ys++xs) t = signed (xs++ys) t := signed_perm List.perm_append_comm t
  rw [hp v] at hb
  rw [hp 0] at hd
  unfold pureDeficit mixedProperDeficit
  have he (a b : Int) : 2*(a-b)*(a+b-3) = 2*(a*a)-2*(b*b)-6*(a-b) := by grind
  rw [he]
  omega

#print axioms full_recombination_restricted
#print axioms restricted_removals
#print axioms k43_labelled
/-- An accessible centre on a nonempty labelled list contains at least two selections. -/
theorem central_two {xs : List Score} (hn : xs ≠ []) (hc : 0 < signed xs 0) :
    2 ≤ signed xs 0 := by
  cases xs with
  | nil => exact False.elim (hn rfl)
  | cons a xs =>
    simp only [signed, zero_sub, zero_add, signed_complement] at hc ⊢
    omega

/-- The arithmetic conclusion of the exact labelled balance at one target. -/
theorem maximum_of_local_credit (xs ys : List Score) (v : Score)
    (hn : xs++ys ≠ []) (hv : v ≠ 0) (hc : 0 < signed (xs++ys) 0)
    (hpaid : 0 ≤ varianceTwice xs ys v + varianceTwice ys xs v +
      2 * (pureDeficit xs ys v + pureDeficit ys xs v))
    (hcredit : (signed (xs++ys) 0 : Int) ≤ mixedProperDeficit xs ys v) :
    signed (xs++ys) v ≤ signed (xs++ys) 0 := by
  have hh := k43_labelled xs ys v hv
  have hc₂ := central_two hn hc
  by_contra hb
  have hneg : 2 * ((signed (xs++ys) 0 : Int) - signed (xs++ys) v) < 0 := by omega
  have hpos : 0 < (signed (xs++ys) 0 : Int) + signed (xs++ys) v - 3 := by omega
  have hprod := Int.mul_neg_of_neg_of_pos hneg hpos
  omega

#print axioms central_two
#print axioms maximum_of_local_credit
def f1Deviation (w : Nat) (o : Fin 8) (positive : Bool) : Counts :=
  if positive then tetrDeviation w o else -tetrDeviation w o

theorem f1_near_modal_certificate (n : Counts) (hn : ∀ p, 0 < n p)
    (hw : tetraWords.contains (parityBits n)) (o : Fin 8)
    (ho : bit (parityBits n) o.val = 0) (b : Bool) :
    let z := f1Deviation (parityBits n) o b
    admissible n z ∧ moment z = 0 ∧ |z o| = 2 ∧
      ∀ p, p ≠ o → |z p| ≤ (bit (parityBits n) p.val : Int) := by
  let w : Fin 256 := ⟨parityBits n, parityBits_lt n⟩
  let t := tetrDeviation w.val o
  have ⟨hd, hm⟩ := tetra_deviation_certificate w hw o ho
  have hmo : moment t = 0 := funext hm
  have hab (p : Fin 8) : |t p| ≤ n p := by
    have hb := (hd p).1
    change |t p| ≤ (if p=o then 2 else (bit (parityBits n) p.val : Int)) at hb
    have hn' := hn p
    by_cases h : p = o
    · subst p
      have hp : n o % 2 = 0 := by rw [← parityBits_at n o, ho]; rfl
      exact le_trans (by simpa only [if_pos rfl] using hb) (by omega)
    · simp only [if_neg h] at hb
      rw [parityBits_at n p] at hb
      omega
  have ht (p : Fin 8) : t p % 2 = n p % 2 := (hd p).2.trans (parityBits_at n p)
  have hother (p : Fin 8) (hp : p ≠ o) : |t p| ≤ (bit (parityBits n) p.val : Int) := by
    simpa only [if_neg hp] using (hd p).1
  have hone : |t o| = 2 := by simp [t, tetrDeviation]
  cases b
  · change admissible n (-t) ∧ moment (-t) = 0 ∧ |(-t) o| = 2 ∧ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p
      have ha := hab p
      have h := ht p
      change |-(t p)| ≤ n p ∧ (-(t p)) % 2 = n p % 2
      rw [abs_neg]
      omega
    · rw [← zero_sub t, moment_sub, moment_zero, hmo, sub_zero]
    · simpa only [Pi.neg_apply, abs_neg] using hone
    · intro p hp
      change |-(t p)| ≤ (bit (parityBits n) p.val : Int)
      rw [abs_neg]
      exact hother p hp
  · exact ⟨fun p => ⟨hab p, ht p⟩, hmo, hone, hother⟩

#print axioms f1_near_modal_certificate
/-- Enumerates the signed score of every labelled choice, keeping multiplicities. -/
def choiceScores : List Score → List Score
  | [] => [0]
  | a::xs => (choiceScores xs).map (fun t => t+a) ++ (choiceScores xs).map (fun t => t-a)

theorem fibre_counts_labelled_choices (xs : List Score) (t : Score) :
    signed xs t = sumN (choiceScores xs) (fun u => if u=t then 1 else 0) := by
  induction xs generalizing t with
  | nil => simp [signed, choiceScores, sumN, eq_comm]
  | cons a xs ih =>
    simp only [signed, choiceScores, sumN_append, sumN_map, ih]
    have hp (u : Score) : (u+a=t) ↔ (u=t-a) := by
      constructor <;> intro h <;> ext i <;> have he := congrFun h i <;>
        simp only [Pi.add_apply, Pi.sub_apply] at he ⊢ <;> omega
    have hm (u : Score) : (u-a=t) ↔ (u=t+a) := by
      constructor <;> intro h <;> ext i <;> have he := congrFun h i <;>
        simp only [Pi.add_apply, Pi.sub_apply] at he ⊢ <;> omega
    simp only [hp, hm]

#print axioms fibre_counts_labelled_choices
private theorem emptyLeft (xs : List Score) (g : List Score → Nat) :
    sumN (partitions xs) (fun p => if p.1 = [] then g p.2 else 0) = g xs := by
  induction xs generalizing g with
  | nil => simp [partitions, sumN]
  | cons a xs ih =>
    simp only [partitions, sumN_append, sumN_map, List.cons_ne_nil, if_false]
    rw [sumN_zero, Nat.zero_add, ih (fun l => g (a :: l))]

private theorem withRight_emptyLeft (xs : List Score) (hn : xs ≠ []) (g : List Score → Nat) :
    withRight xs (fun p => if p.1 = [] then g p.2 else 0) = g xs := by
  cases xs with
  | nil => exact False.elim (hn rfl)
  | cons a xs =>
    unfold withRight
    simp only [partitions, sumN_append, sumN_map, List.cons_ne_nil, if_false]
    have hz : (fun p : List Score × List Score => if p.2=[] then (0 : Nat) else 0) = fun _ => 0 := by
      funext p
      split <;> rfl
    rw [hz]
    rw [sumN_zero, Nat.zero_add, emptyLeft xs (fun l => g (a :: l))]

/-- Mixed residuals with both right sides nonempty and a nonempty combined left side. -/
def mixedProper (xs ys : List Score) (v : Score) : Nat :=
  withRight xs (fun p => withRight ys (fun q => if p.1 = [] ∧ q.1 = [] then 0 else
    signed (p.1 ++ q.1) 0 * signed (p.2 ++ q.2) v))

theorem mixedFull_endpoint (xs ys : List Score) (hx : xs ≠ []) (hy : ys ≠ []) (v : Score) :
    mixedFull xs ys v = signed (xs++ys) v + mixedProper xs ys v := by
  let g : (List Score × List Score) → (List Score × List Score) → Nat := fun p q =>
    signed (p.1++q.1) 0 * signed (p.2++q.2) v
  have split : (fun p => withRight ys (g p)) = fun p =>
      withRight ys (fun q => if p.1=[] ∧ q.1=[] then g p q else 0) +
      withRight ys (fun q => if p.1=[] ∧ q.1=[] then 0 else g p q) := by
    funext p
    rw [← withRight_add]
    congr 1
    funext q
    by_cases h : p.1=[] ∧ q.1=[] <;> simp [h]
  have he (p : List Score × List Score) :
      withRight ys (fun q => if p.1=[] ∧ q.1=[] then g p q else 0) =
        if p.1=[] then signed (p.2++ys) v else 0 := by
    by_cases hp : p.1=[]
    · simp only [hp, true_and, if_true]
      have heq : (fun q => if q.1=[] then g p q else 0) =
          fun q => if q.1=[] then signed (p.2++q.2) v else 0 := by
        funext q
        by_cases hq : q.1=[] <;> simp [g, hp, hq, signed]
      rw [heq, withRight_emptyLeft ys hy (fun l => signed (p.2++l) v)]
    · simp only [hp, false_and, if_false, withRight]
      have heq : (fun p : List Score × List Score => if p.2=[] then (0 : Nat) else 0) = fun _ => 0 := by
        funext p
        split <;> rfl
      rw [heq, sumN_zero]
  unfold mixedFull
  change withRight xs (fun p => withRight ys (g p)) = _
  rw [split, withRight_add]
  have h := withRight_emptyLeft xs hx (fun l => signed (l++ys) v)
  simpa only [he, mixedProper, g] using congrArg (fun z => z + mixedProper xs ys v) h

theorem proper_deficit_as_difference (xs ys : List Score) (hx : xs ≠ []) (hy : ys ≠ []) (v : Score) :
    mixedProperDeficit xs ys v = (mixedProper xs ys 0 : Int) - mixedProper xs ys v := by
  unfold mixedProperDeficit
  rw [mixedFull_endpoint xs ys hx hy 0, mixedFull_endpoint xs ys hx hy v]
  push_cast
  omega

#print axioms mixedFull_endpoint
#print axioms proper_deficit_as_difference
/-- The sum-of-squares inputs for the small hybrid block, including n=0. -/
theorem small_row_squares : ∀ n : Fin 5,
    ((pascal n.val).map (fun c => c*c)).sum = binom (2*n.val) n.val := by decide

#print axioms small_row_squares
end
end CF028




















namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section
local instance : DecidableEq Score := Classical.decEq _

theorem shiftSum_mono (g h : Score → Int) (hle : ∀ t, g t ≤ h t)
    (xs : List Score) (t : Score) : shiftSum g xs t ≤ shiftSum h xs t := by
  have hnon := shiftSum_nonneg (fun u => h u - g u) (fun u => by change 0 ≤ h u - g u; have := hle u; omega) xs t
  rw [shiftSum_sub] at hnon
  omega

/-- The outside assignments attaining a particular score, with constant weight. -/
theorem shiftSum_indicator (xs : List Score) (w t : Score) (k : Int) :
    shiftSum (fun u => if u=w then k else 0) xs t = (signed xs (w-t) : Int)*k := by
  induction xs generalizing t with
  | nil =>
    simp only [shiftSum, signed, sub_eq_zero]
    by_cases h : t=w <;> simp [h, Ne.symm]
  | cons a xs ih =>
    simp only [shiftSum, signed, Nat.cast_add, ih]
    rw [show w-(t-a) = w-t+a by ext i; simp only [Pi.sub_apply, Pi.add_apply]; omega,
        show w-(t+a) = w-t-a by ext i; simp only [Pi.sub_apply, Pi.add_apply]; omega]
    grind

/-- The outside fibres at +v and -v are disjoint payments into the square sum. -/
theorem variance_two_slices (outside inside : List Score) (v : Score) (hv : v ≠ 0) :
    let h : Int := signed inside 0
    let b : Int := signed inside (v+v)
    2 * (signed outside v : Int) * ((h-b)*(h-b)) ≤ varianceTwice outside inside v := by
  let h : Int := signed inside 0
  let b : Int := signed inside (v+v)
  let k := (h-b)*(h-b)
  let g : Score → Int := fun t => (if t=v then k else 0) + (if t= -v then k else 0)
  let f : Score → Int := fun t =>
    ((signed inside (t+v) : Int)-signed inside (t-v))*((signed inside (t+v) : Int)-signed inside (t-v))
  have hvn : v ≠ -v := by
    intro eq
    apply hv
    ext i
    have he := congrFun eq i
    change v i = -v i at he
    change v i = 0
    omega
  have hout (t : Score) : g t ≤ f t := by
    by_cases h1 : t=v
    · subst t
      simp only [g, f, if_true, if_neg hvn, add_zero, sub_self]
      change (h-b)*(h-b) ≤ (b-h)*(b-h)
      grind
    · by_cases h2 : t= -v
      · subst t
        simp only [g, f, if_neg hvn.symm, if_true, zero_add, neg_add_cancel]
        rw [show -v-v= -(v+v) by ext i; simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply]; omega,
            signed_complement]
      · simpa only [g, if_neg h1, if_neg h2, add_zero] using
          int_square_nonneg ((signed inside (t+v) : Int)-signed inside (t-v))
  have hm := shiftSum_mono g f hout outside 0
  change shiftSum g outside 0 ≤ varianceTwice outside inside v at hm
  simp only [g, shiftSum_add, shiftSum_indicator, sub_zero, signed_complement] at hm
  change 2 * (signed outside v : Int) * k ≤ _
  grind

/-- Arithmetic comparison used to turn the two-slice bound into payment of Q. -/
theorem debt_square_bound (a H g : Int) (ha : 2 ≤ a) (hg : 0 ≤ g)
    (hH : (a*a)*(a*a) ≤ H) (hgap : H ≤ a*g) : 4*H ≤ g*g := by
  have ha0 : 0 ≤ a := by omega
  have ha2 : 0 ≤ a*a := Int.mul_nonneg ha0 ha0
  have hH0 : 0 ≤ H := le_trans (Int.mul_nonneg ha2 ha2) hH
  have hsq := Int.mul_nonneg (show 0 ≤ a*g-H by omega)
    (Int.add_nonneg (Int.mul_nonneg ha0 hg) hH0)
  have hsize := Int.mul_nonneg (show 0 ≤ H-(a*a)*(a*a) by omega) hH0
  have hfour : 0 ≤ a*a-4 := by
    have h := Int.mul_nonneg (show 0 ≤ a-2 by omega) (show 0 ≤ a+2 by omega)
    have he : (a-2)*(a+2) = a*a-4 := by grind
    exact he ▸ h
  have hlast := Int.mul_nonneg hfour (Int.mul_nonneg ha2 hH0)
  have he : (a*a)*(g*g-4*H) =
      (a*g-H)*(a*g+H) + (H-(a*a)*(a*a))*H + (a*a-4)*((a*a)*H) := by grind
  have hp := Int.add_nonneg (Int.add_nonneg hsq hsize) hlast
  rw [← he] at hp
  by_contra hb
  have hl := Int.mul_neg_of_pos_of_neg (Int.mul_pos (by omega : 0<a) (by omega : 0<a))
    (show g*g-4*H < 0 by omega)
  omega

def debtQ (outside inside : List Score) (v : Score) : Int :=
  (signed inside 0 : Int) * signed outside v

/-- Payment by the actual labelled variance, given the binomial ratio and size bounds. -/
theorem variance_pays_debt (outside inside : List Score) (v : Score) (hv : v ≠ 0)
    (a : Int) (ha : 2 ≤ a)
    (hsize : (a*a)*(a*a) ≤ (signed inside 0 : Int))
    (hmode : signed inside (v+v) ≤ signed inside 0)
    (hratio : (signed inside 0 : Int) ≤ a*((signed inside 0 : Int)-signed inside (v+v))) :
    8 * debtQ outside inside v ≤ varianceTwice outside inside v := by
  let h : Int := signed inside 0
  let g : Int := h - signed inside (v+v)
  have hg : 0 ≤ g := by dsimp [g,h]; omega
  have hb : 4*h ≤ g*g := debt_square_bound a h g ha hg hsize hratio
  have hpay := Int.mul_nonneg (show 0 ≤ 2*(signed outside v : Int) by omega) (show 0 ≤ g*g-4*h by omega)
  have hsl := variance_two_slices outside inside v hv
  change 2 * (signed outside v : Int) * (g*g) ≤ _ at hsl
  unfold debtQ
  change 8 * (h * (signed outside v : Int)) ≤ _
  have he : (2*(signed outside v : Int))*(g*g-4*h) =
      2*(signed outside v : Int)*(g*g) - 8*(h*(signed outside v : Int)) := by grind
  rw [he] at hpay
  omega

def properPure (outside inside : List Score) (v : Score) : Nat :=
  sumN (properPartitions inside) (fun p => signed (outside++p.1) v * signed p.2 0)

def properPureDeficit (outside inside : List Score) (v : Score) : Int :=
  (properPure outside inside 0 : Int)-properPure outside inside v

theorem pureRemoval_debt_endpoint (outside inside : List Score) (hi : inside ≠ []) (v : Score) :
    pureRemoval outside inside v = signed outside v * signed inside 0 + properPure outside inside v := by
  have he := restricted_endpoints outside inside hi v 0
  rw [restricted_removals] at he
  have hz : signed [] (0 : Score) = 1 := by simp [signed]
  rw [hz, Nat.mul_one] at he
  unfold properPure
  omega

/-- When the outside centre is inaccessible, the endpoint contributes exactly -Q. -/
theorem pureDeficit_exception (outside inside : List Score) (hi : inside ≠ []) (v : Score)
    (hzero : signed outside 0 = 0) :
    pureDeficit outside inside v = properPureDeficit outside inside v - debtQ outside inside v := by
  unfold pureDeficit properPureDeficit debtQ
  rw [pureRemoval_debt_endpoint outside inside hi 0, pureRemoval_debt_endpoint outside inside hi v, hzero]
  push_cast
  grind

#print axioms shiftSum_indicator
#print axioms variance_two_slices
#print axioms debt_square_bound
#print axioms variance_pays_debt
#print axioms pureDeficit_exception
/-- A labelled partition preserves total size and no side gains an occurrence. -/
theorem part_size_and_support (xs : List Score) (p : List Score × List Score)
    (hp : p ∈ partitions xs) : p.1.length + p.2.length = xs.length ∧
      ∀ a ∈ p.1 ++ p.2, a ∈ xs := by
  induction xs generalizing p with
  | nil =>
    have he : p = ([], []) := by simpa [partitions] using hp
    subst p
    simp
  | cons a xs ih =>
    simp only [partitions, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩
    · obtain ⟨hlen, hsub⟩ := ih q hq
      constructor
      · simp only [List.length_cons]; omega
      · intro t ht
        simp only [List.cons_append, List.mem_cons] at ht
        exact List.mem_cons.mpr (ht.elim Or.inl (fun h => Or.inr (hsub t h)))
    · obtain ⟨hlen, hsub⟩ := ih q hq
      constructor
      · simp only [List.length_cons]; omega
      · intro t ht
        simp only [List.mem_append, List.mem_cons] at ht ⊢
        rcases ht with h | h | h
        · exact Or.inr (hsub t (List.mem_append.mpr (Or.inl h)))
        · exact Or.inl h
        · exact Or.inr (hsub t (List.mem_append.mpr (Or.inr h)))

theorem withRight_mono (xs : List Score) (f g : List Score × List Score → Nat)
    (h : ∀ p ∈ partitions xs, p.2 ≠ [] → f p ≤ g p) : withRight xs f ≤ withRight xs g := by
  unfold withRight
  apply sumN_mono
  intro p hp
  by_cases hn : p.2 = []
  · simp [hn]
  · simpa only [if_neg hn] using h p hp hn

def oneSide (w : Nat) (xs : List Score) : Prop :=
  ∀ a ∈ xs, ∃ p : Fin 8, bit w p.val = 1 ∧ cubeScore p = a

theorem side_relabel (w : Nat) (xs : List Score) (h : oneSide w xs) :
    ∃ ys : Cube, ys.map cubeScore = xs ∧ ∀ p ∈ ys, bit w p.val = 1 := by
  induction xs with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons a xs ih =>
    obtain ⟨p,hp,rfl⟩ := h a (by simp)
    obtain ⟨qs,rfl,hqs⟩ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    refine ⟨p::qs, rfl, ?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | he
    · exact hp
    · exact hqs t he

theorem multiplicities_positive_member (xs : Cube) (p : Fin 8) (hp : p ∈ xs) :
    0 < multiplicities xs p := by
  induction xs with
  | nil => simp at hp
  | cons q xs ih =>
    simp only [multiplicities, Pi.add_apply, unitProfile]
    rcases List.mem_cons.mp hp with he | hp
    · subst q
      simpa only [if_pos rfl] using (show 0 < multiplicities xs p + 1 by
        have := multiplicities_nonneg xs p
        omega)
    · have h := ih hp
      split <;> omega

theorem complementary_tetra_bits : ∀ p : Fin 8,
    (bit 105 p.val = 1 → bit 150 p.val = 0) ∧
    (bit 150 p.val = 1 → bit 105 p.val = 0) := by decide

/-- A residual meeting both opposite tetrahedra cannot be a pure odd tetrahedron. -/
theorem not_pure_on_both (xs ys : Cube) (hx : xs ≠ []) (hy : ys ≠ [])
    (ha : ∀ p ∈ xs, bit 105 p.val = 1) (hb : ∀ p ∈ ys, bit 150 p.val = 1) :
    ¬ pureTetra (multiplicities (xs++ys)) := by
  intro h
  obtain ⟨w, hw, hpat⟩ := h
  rcases tetra_mask_cases w hw with h105 | h150
  · cases ys with
    | nil => exact hy rfl
    | cons q qs =>
      have hq := (complementary_tetra_bits q).2 (hb q (by simp))
      have hz := hpat q
      simp only [h105, hq, zero_ne_one, if_false] at hz
      have hp := multiplicities_positive_member (xs++q::qs) q (List.mem_append.mpr (Or.inr (by simp)))
      omega
  · cases xs with
    | nil => exact hx rfl
    | cons p ps =>
      have hp := (complementary_tetra_bits p).1 (ha p (by simp))
      have hz := hpat p
      simp only [h150, hp, zero_ne_one, if_false] at hz
      have hq := multiplicities_positive_member ((p::ps)++ys) p (List.mem_append.mpr (Or.inl (by simp)))
      omega

/-- The nonnegative part of K43 for genuinely mixed proper residuals.
The recurrence is used only below the total input length. -/
theorem mixed_proper_nonnegative (xs ys : List Score) (x y z : Int)
    (hs : oneSide 105 xs) (ht : oneSide 150 ys)
    (smaller : ∀ ns : Cube, ns.length < xs.length + ys.length → 0 < fibre ns 0 →
        fibre ns (doubledTarget x y z) ≤ fibre ns 0) :
    mixedProper xs ys (doubledTarget x y z) ≤ mixedProper xs ys 0 := by
  unfold mixedProper
  apply withRight_mono
  intro p hp hpn
  apply withRight_mono
  intro q hq hqn
  by_cases h : p.1=[] ∧ q.1=[]
  · simp [h]
  · simp only [if_neg h]
    apply Nat.mul_le_mul_left
    obtain ⟨hl, hm⟩ := part_size_and_support xs p hp
    obtain ⟨hr, hqmem⟩ := part_size_and_support ys q hq
    obtain ⟨as, ha, has⟩ := side_relabel 105 p.2 (fun t tm => hs t (hm t (List.mem_append.mpr (Or.inr tm))))
    obtain ⟨bs, hb, hbs⟩ := side_relabel 150 q.2 (fun t tm => ht t (hqmem t (List.mem_append.mpr (Or.inr tm))))
    have hlenA : as.length = p.2.length := by simpa using congrArg List.length ha
    have hlenB : bs.length = q.2.length := by simpa using congrArg List.length hb
    have has' : as ≠ [] := by intro he; simp [he] at ha; exact hpn ha
    have hbs' : bs ≠ [] := by intro he; simp [he] at hb; exact hqn hb
    have hlen : (as++bs).length < xs.length + ys.length := by
      simp only [List.length_append, hlenA, hlenB]
      have hh : 0 < p.1.length + q.1.length := by
        by_contra hn
        have h1 : p.1.length = 0 := by omega
        have h2 : q.1.length = 0 := by omega
        exact h ⟨List.length_eq_zero_iff.mp h1, List.length_eq_zero_iff.mp h2⟩
      omega
    have heq : (as++bs).map cubeScore = p.2++q.2 := by simp [ha,hb]
    have hf (v : Score) : fibre (as++bs) v = signed (p.2++q.2) v := by simp [fibre,heq]
    rw [← hf 0, ← hf (doubledTarget x y z)]
    by_cases hz : 0 < fibre (as++bs) 0
    · exact smaller (as++bs) hlen hz
    · by_contra hh
      obtain ⟨_,_,_,hbad⟩ := inaccessible_witness (as++bs) x y z
        (show fibre (as++bs) 0 = 0 by omega)
        (show fibre (as++bs) (doubledTarget x y z) ≠ 0 by omega)
      exact not_pure_on_both as bs has' hbs' has hbs hbad

#print axioms part_size_and_support
#print axioms not_pure_on_both
#print axioms mixed_proper_nonnegative
/-- The list of signed occupations of all labelled choices. -/
def choiceDeviations : Cube → List Counts
  | [] => [0]
  | p::xs => (choiceDeviations xs).map (fun d => d+unitProfile p) ++
             (choiceDeviations xs).map (fun d => d-unitProfile p)

local instance : DecidableEq Counts := Classical.decEq _

def occupationCount (xs : Cube) (z : Counts) : Nat :=
  sumN (choiceDeviations xs) (fun d => if d=z then 1 else 0)

theorem occupationCount_cons (p : Fin 8) (xs : Cube) (z : Counts) :
    occupationCount (p::xs) z = occupationCount xs (z-unitProfile p) + occupationCount xs (z+unitProfile p) := by
  simp only [occupationCount, choiceDeviations, sumN_append, sumN_map]
  have hp (d : Counts) : d+unitProfile p = z ↔ d=z-unitProfile p := by
    constructor <;> intro h <;> ext i <;> have he := congrFun h i <;>
      simp only [Pi.add_apply, Pi.sub_apply] at he ⊢ <;> omega
  have hm (d : Counts) : d-unitProfile p = z ↔ d=z+unitProfile p := by
    constructor <;> intro h <;> ext i <;> have he := congrFun h i <;>
      simp only [Pi.add_apply, Pi.sub_apply] at he ⊢ <;> omega
  simp only [hp, hm]

theorem score_choice_is_moment (xs : Cube) :
    (choiceDeviations xs).map moment = choiceScores (xs.map cubeScore) := by
  induction xs with
  | nil => simp [choiceDeviations, choiceScores, moment_zero]
  | cons p xs ih =>
    simp only [choiceDeviations, choiceScores, List.map_cons, List.map_append, List.map_map, ← ih,
      Function.comp_def, moment_add, moment_sub, cubeScore]

/-- The signed fibre counts exactly the labelled occupations having that moment. -/
theorem fibre_by_labelled_occupation (xs : Cube) (v : Score) :
    fibre xs v = sumN (choiceDeviations xs) (fun d => if moment d=v then 1 else 0) := by
  unfold fibre
  rw [fibre_counts_labelled_choices, ← score_choice_is_moment, sumN_map]

/-- Number of choices giving a prescribed signed excess at a single profile. -/
def oneDimensional : Nat → Int → Nat
  | 0, z => if z=0 then 1 else 0
  | n+1, z => oneDimensional n (z-1) + oneDimensional n (z+1)

def product8 (a : Fin 8 → Nat) : Nat := a 0*a 1*a 2*a 3*a 4*a 5*a 6*a 7

private theorem product8_one_update (p : Fin 8) (a b c : Fin 8 → Nat)
    (h : ∀ i, i ≠ p → a i=b i ∧ a i=c i) (hp : a p=b p+c p) :
    product8 a = product8 b + product8 c := by
  rcases finEight p with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    unfold product8 <;> grind (splits := 0) [Fin.ext_iff]

private theorem oneDim_product_zero (z : Counts) :
    product8 (fun p => oneDimensional 0 (z p)) = (if z=0 then 1 else 0) := by
  by_cases h : z=0
  · subst z
    simp [product8, oneDimensional]
  · have hn : ∃ p, z p ≠ 0 := by
      by_contra ht
      push_neg at ht
      apply h
      ext i
      exact ht i
    obtain ⟨p,hp⟩ := hn
    rcases finEight p with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [product8, oneDimensional, h, hp]

/-- Product factorisation for the multiplicity of an individual signed occupation. -/
theorem occupationCount_product (xs : Cube) (z : Counts) :
    occupationCount xs z = product8 (fun p => oneDimensional (multiplicities xs p).toNat (z p)) := by
  induction xs generalizing z with
  | nil => simp [occupationCount, choiceDeviations, sumN, multiplicities, oneDim_product_zero, eq_comm]
  | cons p xs ih =>
    rw [occupationCount_cons, ih, ih]
    symm
    apply product8_one_update p
    · intro i hi
      have he : i ≠ p := hi
      simp [multiplicities, unitProfile, he]
    · have hpos := multiplicities_nonneg xs p
      have hinc : (multiplicities xs p+1).toNat = (multiplicities xs p).toNat+1 := by omega
      simp only [multiplicities, Pi.add_apply, Pi.sub_apply, unitProfile, if_true, hinc, oneDimensional]

#print axioms occupationCount_cons
#print axioms fibre_by_labelled_occupation
#print axioms occupationCount_product
/-- Proper partitions are full labelled partitions with neither list empty. -/
theorem proper_part_facts (xs : List Score) (p : List Score × List Score)
    (hp : p ∈ properPartitions xs) : p ∈ partitions xs ∧ p.1 ≠ [] ∧ p.2 ≠ [] := by
  induction xs generalizing p with
  | nil => simp [properPartitions] at hp
  | cons a xs ih =>
    cases xs with
    | nil => simp [properPartitions] at hp
    | cons b xs =>
      simp only [properPartitions, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
        or_false] at hp
      have leftFull (ys : List Score) : (ys,[]) ∈ partitions ys := by
        induction ys with
        | nil => simp [partitions]
        | cons h ts ht =>
          exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨(ts,[]),ht,rfl⟩))
      have rightFull (ys : List Score) : ([],ys) ∈ partitions ys := by
        induction ys with
        | nil => simp [partitions]
        | cons h ts ht =>
          exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨([],ts),ht,rfl⟩))
      rcases hp with (⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩) | rfl | rfl
      · obtain ⟨hm, _, hb⟩ := ih q hq
        exact ⟨List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨q,hm,rfl⟩)), by simp, hb⟩
      · obtain ⟨hm, ha, _⟩ := ih q hq
        exact ⟨List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨q,hm,rfl⟩)), ha, by simp⟩
      · exact ⟨List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨([],b::xs),rightFull _,rfl⟩)), by simp, by simp⟩
      · exact ⟨List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨(b::xs,[]),leftFull _,rfl⟩)), by simp, by simp⟩

/-- Local comparison on an input which meets both opposite tetrahedra and is strictly smaller. -/
theorem signed_cross_le (us vs : List Score) (x y z : Int) (bound : Nat)
    (hu : us ≠ []) (hv : vs ≠ []) (hs : oneSide 105 us) (ht : oneSide 150 vs)
    (hlen : us.length+vs.length < bound)
    (smaller : ∀ ns : Cube, ns.length < bound → 0 < fibre ns 0 →
        fibre ns (doubledTarget x y z) ≤ fibre ns 0) :
    signed (us++vs) (doubledTarget x y z) ≤ signed (us++vs) 0 := by
  obtain ⟨as, ha, has⟩ := side_relabel 105 us hs
  obtain ⟨bs, hb, hbs⟩ := side_relabel 150 vs ht
  have hlenA : as.length = us.length := by simpa using congrArg List.length ha
  have hlenB : bs.length = vs.length := by simpa using congrArg List.length hb
  have has' : as ≠ [] := by intro he; simp [he] at ha; exact hu ha
  have hbs' : bs ≠ [] := by intro he; simp [he] at hb; exact hv hb
  have hlen' : (as++bs).length < bound := by simpa only [List.length_append, hlenA, hlenB] using hlen
  have heq : (as++bs).map cubeScore = us++vs := by simp [ha,hb]
  have hf (v : Score) : fibre (as++bs) v = signed (us++vs) v := by simp [fibre,heq]
  rw [← hf 0, ← hf (doubledTarget x y z)]
  by_cases hz : 0 < fibre (as++bs) 0
  · exact smaller (as++bs) hlen' hz
  · by_contra hh
    obtain ⟨_,_,_,hbad⟩ := inaccessible_witness (as++bs) x y z
      (show fibre (as++bs) 0 = 0 by omega)
      (show fibre (as++bs) (doubledTarget x y z) ≠ 0 by omega)
    exact not_pure_on_both as bs has' hbs' has hbs hbad

/-- All strictly interior pure removals have nonnegative total deficit. -/
theorem proper_pure_nonnegative (outside inside : List Score) (x y z : Int)
    (ho : outside ≠ []) (hside : (oneSide 105 outside ∧ oneSide 150 inside) ∨
        (oneSide 150 outside ∧ oneSide 105 inside))
    (smaller : ∀ ns : Cube, ns.length < outside.length + inside.length → 0 < fibre ns 0 →
        fibre ns (doubledTarget x y z) ≤ fibre ns 0) :
    0 ≤ properPureDeficit outside inside (doubledTarget x y z) := by
  have hh : properPure outside inside (doubledTarget x y z) ≤ properPure outside inside 0 := by
    unfold properPure
    apply sumN_mono
    intro p hp
    have ⟨hpart, hleft, hright⟩ := proper_part_facts inside p hp
    obtain ⟨hsize, hmem⟩ := part_size_and_support inside p hpart
    have hl := List.length_pos_iff.mpr hright
    have hlen : outside.length+p.1.length < outside.length+inside.length := by omega
    have hsub {w : Nat} (hs : oneSide w inside) : oneSide w p.1 :=
      fun a ha => hs a (hmem a (List.mem_append.mpr (Or.inl ha)))
    apply Nat.mul_le_mul_right
    rcases hside with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact signed_cross_le outside p.1 x y z _ ho hleft h1 (hsub h2) hlen smaller
    · rw [signed_perm List.perm_append_comm (doubledTarget x y z), signed_perm List.perm_append_comm 0]
      exact signed_cross_le p.1 outside x y z _ hleft ho (hsub h2) h1 (by omega) smaller
  unfold properPureDeficit
  omega

/-- Every retained pure term is nonnegative, once the certified endpoint payment applies. -/
theorem paid_pure_deficit (outside inside : List Score) (hi : inside ≠ []) (v : Score)
    (hzero : signed outside 0 = 0) (hproper : 0 ≤ properPureDeficit outside inside v)
    (hpay : 8 * debtQ outside inside v ≤ varianceTwice outside inside v) :
    0 ≤ varianceTwice outside inside v + 2 * pureDeficit outside inside v := by
  rw [pureDeficit_exception outside inside hi v hzero]
  have hq : 0 ≤ debtQ outside inside v := Int.mul_nonneg (by omega : 0 ≤ (signed inside 0 : Int)) (by omega)
  omega

#print axioms proper_part_facts
#print axioms signed_cross_le
#print axioms proper_pure_nonnegative
#print axioms paid_pure_deficit
/-- The binomial coefficients by Pascal recurrence. -/
def choosePascal : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => choosePascal n k + choosePascal n (k+1)

theorem oneDimensional_below (n : Nat) (z : Int) (h : z < -(n : Int)) :
    oneDimensional n z = 0 := by
  induction n generalizing z with
  | zero =>
    have hz : z ≠ 0 := by omega
    simp [oneDimensional, hz]
  | succ n ih =>
    simp only [oneDimensional]
    rw [ih (z-1) (by omega), ih (z+1) (by omega)]

theorem choosePascal_zero (n : Nat) : choosePascal n 0 = 1 := by cases n <;> rfl

theorem oneDimensional_binomial (n k : Nat) :
    oneDimensional n (2*(k : Int) - (n : Int)) = choosePascal n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ k =>
      have hn : 2*((k+1 : Nat) : Int) - ((0 : Nat) : Int) ≠ 0 := by omega
      simp only [oneDimensional, choosePascal, if_neg hn]
  | succ n ih =>
    cases k with
    | zero =>
      have hbad : 2*((0 : Nat) : Int) - ((n+1 : Nat) : Int) - 1 < -(n : Int) := by omega
      have he : 2*((0 : Nat) : Int) - ((n+1 : Nat) : Int) + 1 = 2*((0 : Nat) : Int) - (n : Int) := by omega
      simp only [oneDimensional, oneDimensional_below n _ hbad, he, ih, zero_add, choosePascal_zero]
    | succ k =>
      have h1 : 2*((k+1 : Nat) : Int) - ((n+1 : Nat) : Int) - 1 = 2*(k : Int) - (n : Int) := by omega
      have h2 : 2*((k+1 : Nat) : Int) - ((n+1 : Nat) : Int) + 1 = 2*((k+1 : Nat) : Int) - (n : Int) := by omega
      simp only [oneDimensional, choosePascal, h1, h2, ih]

def selectedAt (xs : Cube) (z : Counts) (p : Fin 8) : Nat :=
  ((multiplicities xs p + z p)/2).toNat

/-- Exact number of labelled selections at an admissible occupation, as a product of binomials. -/
theorem occupationCount_binomial (xs : Cube) (z : Counts) (hz : admissible (multiplicities xs) z) :
    occupationCount xs z = product8 (fun p => choosePascal (multiplicities xs p).toNat (selectedAt xs z p)) := by
  rw [occupationCount_product]
  congr 1
  funext p
  have hn := multiplicities_nonneg xs p
  have ⟨hl, _⟩ := abs_le.mp (hz p).1
  have hp := (hz p).2
  have hnum : 0 ≤ (multiplicities xs p + z p)/2 := by omega
  have hcast := Int.toNat_of_nonneg hnum
  have hcastN := Int.toNat_of_nonneg hn
  have he : 2*(selectedAt xs z p : Int)-(multiplicities xs p).toNat = z p := by
    change 2*(((multiplicities xs p + z p)/2).toNat : Int) - ((multiplicities xs p).toNat : Int) = z p
    rw [hcast, hcastN]
    omega
  rw [← oneDimensional_binomial, he]

#print axioms oneDimensional_binomial
#print axioms occupationCount_binomial
/-- The full pure contribution with an accessible outside centre. -/
theorem pureDeficit_accessible (outside inside : List Score) (hi : inside ≠ []) (v : Score)
    (hle : signed outside v ≤ signed outside 0) :
    properPureDeficit outside inside v ≤ pureDeficit outside inside v := by
  unfold properPureDeficit pureDeficit
  rw [pureRemoval_debt_endpoint outside inside hi 0, pureRemoval_debt_endpoint outside inside hi v]
  push_cast
  have hw := Nat.mul_le_mul_right (signed inside 0) hle
  have hw' : (signed outside v : Int)*signed inside 0 ≤ (signed outside 0 : Int)*signed inside 0 := by
    exact_mod_cast hw
  omega

/-- The variance and pure terms are nonnegative under a binomial estimate only at the exceptional endpoint. -/
theorem pure_side_budget (outside inside : List Score) (x y z : Int)
    (ho : outside ≠ []) (hi : inside ≠ [])
    (hside : (oneSide 105 outside ∧ oneSide 150 inside) ∨ (oneSide 150 outside ∧ oneSide 105 inside))
    (hv : doubledTarget x y z ≠ 0)
    (smaller : ∀ ns : Cube, ns.length < outside.length + inside.length → 0 < fibre ns 0 →
        fibre ns (doubledTarget x y z) ≤ fibre ns 0)
    (hbin : 0 < signed inside 0 → signed outside 0 = 0 → 0 < signed outside (doubledTarget x y z) →
      ∃ a : Int, 2 ≤ a ∧ (a*a)*(a*a) ≤ (signed inside 0 : Int) ∧
        signed inside (doubledTarget x y z+doubledTarget x y z) ≤ signed inside 0 ∧
        (signed inside 0 : Int) ≤ a*((signed inside 0 : Int)-signed inside (doubledTarget x y z+doubledTarget x y z))) :
    0 ≤ varianceTwice outside inside (doubledTarget x y z) +
        2 * pureDeficit outside inside (doubledTarget x y z) := by
  let v := doubledTarget x y z
  have hproper := proper_pure_nonnegative outside inside x y z ho hside smaller
  have hvar := varianceTwice_nonneg outside inside v
  change 0 ≤ varianceTwice outside inside v + 2 * pureDeficit outside inside v
  change 0 ≤ properPureDeficit outside inside v at hproper
  by_cases hc : 0 < signed outside 0
  · have hside' : ∃ w, oneSide w outside := hside.elim (fun h => ⟨105,h.1⟩) (fun h => ⟨150,h.1⟩)
    obtain ⟨w,hw⟩ := hside'
    obtain ⟨a,ha,_⟩ := side_relabel w outside hw
    have hl : a.length = outside.length := by simpa using congrArg List.length ha
    have hs : a.length < outside.length + inside.length := by
      have := List.length_pos_iff.mpr hi
      omega
    have hcomp := smaller a hs (by simpa [fibre,ha] using hc)
    have he : signed outside v ≤ signed outside 0 := by simpa [fibre,ha,v] using hcomp
    have hpos := pureDeficit_accessible outside inside hi v he
    omega
  · have hz₀ : signed outside 0 = 0 := by omega
    by_cases hpos : 0 < signed outside v
    · by_cases hci : 0 < signed inside 0
      · obtain ⟨a,ha,hsize,hmode,hratio⟩ := hbin hci hz₀ hpos
        exact paid_pure_deficit outside inside hi v hz₀ hproper
          (variance_pays_debt outside inside v hv a ha hsize hmode hratio)
      · have hi0 : signed inside 0 = 0 := by omega
        have hpay : 8 * debtQ outside inside v ≤ varianceTwice outside inside v := by
          simpa [debtQ,hi0] using hvar
        exact paid_pure_deficit outside inside hi v hz₀ hproper hpay
    · have hle : signed outside v ≤ signed outside 0 := by omega
      have hn := pureDeficit_accessible outside inside hi v hle
      omega

#print axioms pureDeficit_accessible
#print axioms pure_side_budget
/-- The support of a list, without repetition. -/
def uniqueSupport {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a::xs => if a ∈ xs then uniqueSupport xs else a::uniqueSupport xs

theorem mem_uniqueSupport {α : Type} [DecidableEq α] (xs : List α) (a : α) :
    a ∈ uniqueSupport xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [uniqueSupport]
  | cons b xs ih =>
    by_cases h : b ∈ xs
    · simp only [uniqueSupport, if_pos h, ih, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | ha)
        · exact h
        · exact ha
    · simp [uniqueSupport, h, ih]

theorem nodup_uniqueSupport {α : Type} [DecidableEq α] (xs : List α) : (uniqueSupport xs).Nodup := by
  induction xs with
  | nil => simp [uniqueSupport]
  | cons a xs ih =>
    by_cases h : a ∈ xs <;> simp [uniqueSupport, h, ih, mem_uniqueSupport]

def listMultiplicity {α : Type} [DecidableEq α] (xs : List α) (a : α) : Nat :=
  sumN xs (fun x => if x=a then 1 else 0)

private theorem singleWeight {α : Type} [DecidableEq α] (xs : List α) (a : α) (k : Nat)
    (hn : xs.Nodup) : sumN xs (fun p => if p=a then k else 0) = if a ∈ xs then k else 0 := by
  induction xs with
  | nil => simp [sumN]
  | cons b xs ih =>
    have hp := List.nodup_cons.mp hn
    unfold sumN at *
    simp only [List.map_cons, List.sum_cons]
    rw [ih hp.2]
    by_cases h : b=a
    · subst b
      simp [hp.1]
    · simp [h, Ne.symm h]

/-- A sum over labelled choices regroups into a sum weighted by exact multiplicity. -/
theorem sumN_by_uniqueSupport {α : Type} [DecidableEq α] (xs : List α) (f : α → Nat) :
    sumN xs f = sumN (uniqueSupport xs) (fun d => listMultiplicity xs d * f d) := by
  induction xs with
  | nil => simp [sumN, uniqueSupport]
  | cons a xs ih =>
    have hdelta (d : α) : listMultiplicity (a::xs) d * f d =
        (if a=d then f a else 0) + listMultiplicity xs d * f d := by
      by_cases h : a=d
      · subst d
        simp [listMultiplicity, sumN, Nat.add_mul]
      · simp [listMultiplicity, sumN, h]
    have hh : sumN (uniqueSupport xs) (fun d => listMultiplicity (a::xs) d * f d) =
        (if a ∈ xs then f a else 0) + sumN xs f := by
      simp only [hdelta, sumN_add]
      rw [show (fun d => if a=d then f a else 0) = (fun d => if d=a then f a else 0) by
        funext d
        by_cases h : d=a
        · subst d; rfl
        · simp [h, Ne.symm h]]
      rw [singleWeight _ _ _ (nodup_uniqueSupport xs), ← ih]
      simp only [mem_uniqueSupport]
    by_cases h : a ∈ xs
    · simpa only [uniqueSupport, if_pos h, sumN, List.map_cons, List.sum_cons] using hh.symm
    · have hzero : listMultiplicity xs a = 0 := by
        have he : ∀ x ∈ xs, (if x=a then 1 else (0 : Nat)) ≤ 0 := by
          intro x hx
          have he : x ≠ a := by intro e; exact h (e ▸ hx)
          simp [he]
        have le := sumN_mono _ _ _ he
        rw [sumN_zero] at le
        exact Nat.eq_zero_of_le_zero le
      have hm : listMultiplicity (a::xs) a = 1 := by
        have hrec : listMultiplicity (a::xs) a = 1 + listMultiplicity xs a := by simp [listMultiplicity,sumN]
        omega
      simp only [uniqueSupport, if_neg h]
      change f a + sumN xs f = listMultiplicity (a::xs) a * f a +
        sumN (uniqueSupport xs) (fun d => listMultiplicity (a::xs) d * f d)
      rw [hh, if_neg h, zero_add, hm, Nat.one_mul]

theorem labelled_occupation_admissible (xs : Cube) (z : Counts) :
    z ∈ choiceDeviations xs ↔ admissible (multiplicities xs) z := by
  induction xs generalizing z with
  | nil =>
    simp only [choiceDeviations, List.mem_singleton, multiplicities]
    constructor
    · rintro rfl
      intro p
      simp
    · intro hz
      ext p
      have ⟨hl,hu⟩ := abs_le.mp (hz p).1
      change z p = 0
      change -0 ≤ z p at hl
      change z p ≤ 0 at hu
      omega
  | cons p xs ih =>
    simp only [choiceDeviations, List.mem_append, List.mem_map, multiplicities]
    constructor
    · rintro (⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩)
      · exact (admissible_extend _ _ _ ((ih d).mp hd)).1
      · exact (admissible_extend _ _ _ ((ih d).mp hd)).2
    · intro hz
      rcases admissible_shrink _ _ p (multiplicities_nonneg xs p) hz with h | h
      · exact Or.inl ⟨z-unitProfile p, (ih _).mpr h, sub_add_cancel _ _⟩
      · exact Or.inr ⟨z+unitProfile p, (ih _).mpr h, add_sub_cancel_right _ _⟩

/-- The fibre is the sum of binomial occupation weights, once per admissible occupation. -/
theorem fibre_weighted_occupations (xs : Cube) (v : Score) :
    fibre xs v = sumN (uniqueSupport (choiceDeviations xs)) (fun d => if moment d=v then
      product8 (fun p => choosePascal (multiplicities xs p).toNat (selectedAt xs d p)) else 0) := by
  rw [fibre_by_labelled_occupation, sumN_by_uniqueSupport]
  apply Nat.le_antisymm <;> apply sumN_mono <;> intro d hd
  all_goals
    have ha := (labelled_occupation_admissible xs d).mp ((mem_uniqueSupport _ _).mp hd)
    have hb := occupationCount_binomial xs d ha
    change listMultiplicity (choiceDeviations xs) d = _ at hb
    by_cases h : moment d=v <;> simp [h,hb]

#print axioms nodup_uniqueSupport
#print axioms labelled_occupation_admissible
#print axioms sumN_by_uniqueSupport
#print axioms fibre_weighted_occupations
/-- The weighted Pascal identity, in a form with no division. -/
theorem choosePascal_weight (n k : Nat) :
    (k+1)*choosePascal (n+1) (k+1) = (n+1)*choosePascal n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [choosePascal]
  | succ n ih =>
    cases k with
    | zero =>
      have h := ih 0
      simp only [zero_add, Nat.one_mul, choosePascal_zero] at h
      rw [show choosePascal (n+2) 1 = choosePascal (n+1) 0 + choosePascal (n+1) 1 by rfl]
      simp only [choosePascal_zero, zero_add, Nat.one_mul, h]
      omega
    | succ k =>
      have h1 := ih k
      have h2 := ih (k+1)
      have he1 : choosePascal (n+2) (k+2) = choosePascal (n+1) (k+1)+choosePascal (n+1) (k+2) := rfl
      have he2 : choosePascal (n+1) (k+1) = choosePascal n k+choosePascal n (k+1) := rfl
      rw [he1]
      grind

/-- Comparing one step toward the middle in a Pascal row. -/
theorem choosePascal_step (n k : Nat) (h : 2*k+1 ≤ n) :
    choosePascal n k ≤ choosePascal n (k+1) := by
  have hw := choosePascal_weight n k
  have hr : choosePascal (n+1) (k+1) = choosePascal n k+choosePascal n (k+1) := rfl
  rw [hr] at hw
  rw [Nat.mul_add] at hw
  by_contra ht
  have hn : choosePascal n (k+1) < choosePascal n k := by omega
  have hlt := Nat.mul_lt_mul_of_pos_left hn (show 0<k+1 by omega)
  have hge := Nat.mul_le_mul_right (choosePascal n k) (show (k+1)+(k+1) ≤ n+1 by omega)
  rw [Nat.add_mul] at hge
  omega

theorem choosePascal_increasing_half (n i j : Nat) (hij : i ≤ j) (hj : 2*j ≤ n) :
    choosePascal n i ≤ choosePascal n j := by
  induction j with
  | zero =>
    have h : i=0 := by omega
    simp [h]
  | succ j ih =>
    by_cases h : i=j+1
    · simp [h]
    · exact le_trans (ih (by omega) (by omega)) (choosePascal_step n j (by omega))

theorem oneDimensional_neg (n : Nat) (z : Int) : oneDimensional n (-z) = oneDimensional n z := by
  induction n generalizing z with
  | zero => simp [oneDimensional, neg_eq_zero]
  | succ n ih =>
    simp only [oneDimensional]
    rw [show -z-1 = -(z+1) by omega, show -z+1 = -(z-1) by omega, ih, ih, Nat.add_comm]

theorem choosePascal_symmetric (n k : Nat) (h : k ≤ n) : choosePascal n (n-k) = choosePascal n k := by
  rw [← oneDimensional_binomial, ← oneDimensional_binomial]
  rw [show 2*((n-k : Nat) : Int)-(n : Int) = -(2*(k : Int)-(n : Int)) by omega, oneDimensional_neg]

theorem choosePascal_outside (n k : Nat) (h : n<k) : choosePascal n k = 0 := by
  rw [← oneDimensional_binomial,
      ← oneDimensional_neg n (2*(k : Int)-(n : Int)), oneDimensional_below n _ (by omega)]

/-- Uniform off-centre upper bound in an even binomial row. -/
theorem even_binomial_off_centre (m k : Nat) (hm : 1 ≤ m) (hk : k ≠ m) :
    choosePascal (2*m) k ≤ choosePascal (2*m) (m-1) := by
  by_cases h : k ≤ m
  · apply choosePascal_increasing_half <;> omega
  · by_cases ht : k ≤ 2*m
    · rw [← choosePascal_symmetric (2*m) k ht]
      apply choosePascal_increasing_half <;> omega
    · rw [choosePascal_outside (2*m) k (by omega)]
      exact Nat.zero_le _

/-- Exact first-step ratio, used when a displacement moves a minimal half-multiplicity. -/
theorem even_binomial_ratio (m : Nat) (hm : 1 ≤ m) :
    (m+1)*choosePascal (2*m) (m-1) = m*choosePascal (2*m) m := by
  have hw := choosePascal_weight (2*m) (m-1)
  have he : m-1+1=m := by omega
  have hr : choosePascal (2*m+1) (m-1+1) = choosePascal (2*m) (m-1)+choosePascal (2*m) (m-1+1) := rfl
  rw [hr, he, Nat.mul_add, Nat.add_mul, Nat.one_mul] at hw
  have hh : (2*m)*choosePascal (2*m) (m-1) = 2*(m*choosePascal (2*m) (m-1)) := by grind
  rw [hh] at hw
  rw [Nat.add_mul, Nat.one_mul]
  omega

#print axioms choosePascal_weight
#print axioms choosePascal_symmetric
#print axioms even_binomial_off_centre
#print axioms even_binomial_ratio
/-- There is no nonzero occupation deviation of score zero on a tetrahedral support. -/
theorem tetra_zero_deviation (w : Fin 256) (hw : tetraWords.contains w.val) (d : Counts)
    (hout : ∀ p : Fin 8, bit w.val p.val = 0 → d p=0) (hm : moment d=0) : d=0 := by
  have h0 := congrFun hm 0
  have h1 := congrFun hm 1
  have h2 := congrFun hm 2
  have h3 := congrFun hm 3
  rcases tetra_mask_cases w hw with h | h
  · have c1 := hout 1 (by rw [h]; decide)
    have c2 := hout 2 (by rw [h]; decide)
    have c4 := hout 4 (by rw [h]; decide)
    have c7 := hout 7 (by rw [h]; decide)
    norm_num [moment, c1,c2,c4,c7, Pi.zero_apply] at h0 h1 h2 h3
    ext p
    rcases finEight p with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Pi.zero_apply] <;> omega
  · have c0 := hout 0 (by rw [h]; decide)
    have c3 := hout 3 (by rw [h]; decide)
    have c5 := hout 5 (by rw [h]; decide)
    have c6 := hout 6 (by rw [h]; decide)
    norm_num [moment, c0,c3,c5,c6, Pi.zero_apply] at h0 h1 h2 h3
    ext p
    rcases finEight p with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Pi.zero_apply] <;> omega

theorem tetra_injective (w : Fin 256) (hw : tetraWords.contains w.val) (a b : Counts)
    (ha : ∀ p : Fin 8, bit w.val p.val = 0 → a p=0)
    (hb : ∀ p : Fin 8, bit w.val p.val = 0 → b p=0) (hm : moment a=moment b) : a=b := by
  have hh : a-b=0 := tetra_zero_deviation w hw (a-b)
    (fun p hp => by simp [Pi.sub_apply, ha p hp, hb p hp]) (by rw [moment_sub, hm, sub_self])
  exact sub_eq_zero.mp hh

/-- An odd target moves every occupied profile of a tetrahedron at doubled displacement. -/
theorem tetra_doubled_odd_moves_all (w : Fin 256) (hw : tetraWords.contains w.val) (d : Counts)
    (x y z : Int) (ho : (x+y+z)%2=1)
    (hout : ∀ p : Fin 8, bit w.val p.val = 0 → d p=0)
    (hm : moment d = doubledTarget (2*x) (2*y) (2*z)) :
    ∀ p : Fin 8, bit w.val p.val = 1 → d p ≠ 0 := by
  have h0 := congrFun hm 0
  have h1 := congrFun hm 1
  have h2 := congrFun hm 2
  have h3 := congrFun hm 3
  intro p hp
  rcases tetra_mask_cases w hw with h | h
  · have c1 := hout 1 (by rw [h]; decide)
    have c2 := hout 2 (by rw [h]; decide)
    have c4 := hout 4 (by rw [h]; decide)
    have c7 := hout 7 (by rw [h]; decide)
    norm_num [moment, doubledTarget, c1,c2,c4,c7] at h0 h1 h2 h3
    rw [h] at hp
    rcases finEight p with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · intro hz; omega
    · exact False.elim ((by decide : bit 105 1 ≠ 1) hp)
    · exact False.elim ((by decide : bit 105 2 ≠ 1) hp)
    · intro hz; omega
    · exact False.elim ((by decide : bit 105 4 ≠ 1) hp)
    · intro hz; omega
    · intro hz; omega
    · exact False.elim ((by decide : bit 105 7 ≠ 1) hp)
  · have c0 := hout 0 (by rw [h]; decide)
    have c3 := hout 3 (by rw [h]; decide)
    have c5 := hout 5 (by rw [h]; decide)
    have c6 := hout 6 (by rw [h]; decide)
    norm_num [moment, doubledTarget, c0,c3,c5,c6] at h0 h1 h2 h3
    rw [h] at hp
    rcases finEight p with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim ((by decide : bit 150 0 ≠ 1) hp)
    · intro hz; omega
    · intro hz; omega
    · exact False.elim ((by decide : bit 150 3 ≠ 1) hp)
    · intro hz; omega
    · exact False.elim ((by decide : bit 150 5 ≠ 1) hp)
    · exact False.elim ((by decide : bit 150 6 ≠ 1) hp)
    · intro hz; omega

#print axioms tetra_zero_deviation
#print axioms tetra_injective
#print axioms tetra_doubled_odd_moves_all
/-- Occupations vanish outside the support of the configuration. -/
theorem admissible_off_support (ns d : Counts) (hd : admissible ns d) (p : Fin 8)
    (hp : ns p=0) : d p=0 := by
  have ⟨hl,hu⟩ := abs_le.mp (hd p).1
  omega

/-- The unique admissible occupation on a tetrahedral support gives the entire fibre. -/
theorem tetra_fibre_weight (xs : Cube) (w : Fin 256) (hw : tetraWords.contains w.val)
    (hout : ∀ p : Fin 8, bit w.val p.val=0 → multiplicities xs p=0)
    (d : Counts) (hd : admissible (multiplicities xs) d) :
    fibre xs (moment d) = product8 (fun p => choosePascal (multiplicities xs p).toNat (selectedAt xs d p)) := by
  let ds := uniqueSupport (choiceDeviations xs)
  let W := product8 (fun p => choosePascal (multiplicities xs p).toNat (selectedAt xs d p))
  have he (z : Counts) (hz : z ∈ ds) : moment z=moment d ↔ z=d := by
    constructor
    · intro hm
      have ha := (labelled_occupation_admissible xs z).mp ((mem_uniqueSupport _ _).mp hz)
      exact tetra_injective w hw z d (fun p h => admissible_off_support _ _ ha p (hout p h))
        (fun p h => admissible_off_support _ _ hd p (hout p h)) hm
    · rintro rfl; rfl
  have hd' : d ∈ ds := (mem_uniqueSupport _ _).mpr ((labelled_occupation_admissible xs d).mpr hd)
  rw [fibre_weighted_occupations]
  change sumN ds (fun z => if moment z=moment d then _ else 0) = W
  have hsum : sumN ds (fun z => if moment z=moment d then
      product8 (fun p => choosePascal (multiplicities xs p).toNat (selectedAt xs z p)) else 0) =
      sumN ds (fun z => if z=d then W else 0) := by
    apply Nat.le_antisymm <;> apply sumN_mono <;> intro z hz
    all_goals
      simp only [he z hz]
      by_cases h : z=d
      · subst z; simp [W]
      · simp [h]
  rw [hsum, singleWeight _ _ _ (nodup_uniqueSupport _), if_pos hd']

/-- Centre accessibility on a tetrahedral support forces every binomial multiplicity even. -/
theorem tetra_centre_all_even (xs : Cube) (w : Fin 256) (hw : tetraWords.contains w.val)
    (hout : ∀ p : Fin 8, bit w.val p.val=0 → multiplicities xs p=0)
    (hc : 0 < fibre xs 0) : ∀ p, multiplicities xs p % 2 = 0 := by
  obtain ⟨d,hd,hm⟩ := (signed_positive_iff xs 0).mp hc
  have he := tetra_zero_deviation w hw d (fun p h => admissible_off_support _ _ hd p (hout p h)) hm
  subst d
  intro p
  simpa only [Pi.zero_apply, Int.zero_emod] using (hd p).2.symm

/-- The central coefficient on an even row is at least the half-size plus one. -/
theorem even_binomial_growth (m : Nat) (hm : 1 ≤ m) : m+1 ≤ choosePascal (2*m) m := by
  have hw := choosePascal_weight (2*m-1) 0
  have he : 2*m-1+1=2*m := by omega
  rw [zero_add, Nat.one_mul, he, choosePascal_zero, Nat.mul_one] at hw
  have h := choosePascal_increasing_half (2*m) 1 m hm (by omega)
  omega

#print axioms tetra_fibre_weight
#print axioms tetra_centre_all_even
#print axioms even_binomial_growth
def tetraProfile (w : Nat) (i : Fin 4) : Fin 8 :=
  if w=105 then (([0,3,5,6] : List (Fin 8))[i.val]?.getD 0)
  else (([1,2,4,7] : List (Fin 8))[i.val]?.getD 0)

def product4 (f : Fin 4 → Nat) : Nat := f 0*f 1*f 2*f 3

theorem tetraProfile_inside (w : Fin 256) (hw : tetraWords.contains w.val) (i : Fin 4) :
    bit w.val (tetraProfile w.val i).val = 1 := by
  rcases tetra_mask_cases w hw with h | h
  · rw [h]; exact (by decide : ∀ i : Fin 4, bit 105 (tetraProfile 105 i).val = 1) i
  · rw [h]; exact (by decide : ∀ i : Fin 4, bit 150 (tetraProfile 150 i).val = 1) i

theorem product_on_tetra (w : Fin 256) (hw : tetraWords.contains w.val) (f : Fin 8 → Nat)
    (hf : ∀ p : Fin 8, bit w.val p.val=0 → f p=1) :
    product8 f = product4 (fun i => f (tetraProfile w.val i)) := by
  rcases tetra_mask_cases w hw with h | h
  · have c1 := hf 1 (by rw [h]; decide)
    have c2 := hf 2 (by rw [h]; decide)
    have c4 := hf 4 (by rw [h]; decide)
    have c7 := hf 7 (by rw [h]; decide)
    simp [h,product8,product4,tetraProfile,c1,c2,c4,c7]; left; rfl
  · have c0 := hf 0 (by rw [h]; decide)
    have c3 := hf 3 (by rw [h]; decide)
    have c5 := hf 5 (by rw [h]; decide)
    have c6 := hf 6 (by rw [h]; decide)
    simp [h,product8,product4,tetraProfile,c0,c3,c5,c6]; left; rfl

theorem product4_mono (f g : Fin 4 → Nat) (h : ∀ i, f i≤g i) : product4 f ≤ product4 g :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (h 0) (h 1)) (h 2)) (h 3)

theorem product4_scale (f : Fin 4 → Nat) (i : Fin 4) (a : Nat) :
    product4 (fun j => if j=i then a*f j else f j) = a*product4 f := by
  rcases finFour i with rfl | rfl | rfl | rfl <;> norm_num [product4] <;> ac_rfl

theorem product4_one_strict_factor (B H : Fin 4 → Nat) (i : Fin 4) (m : Nat)
    (h : ∀ j, B j≤H j) (hi : (m+1)*B i ≤ m*H i) :
    (m+1)*product4 B ≤ m*product4 H := by
  rw [← product4_scale B i, ← product4_scale H i]
  apply product4_mono
  intro j
  by_cases he : j=i
  · subst j; simpa using hi
  · simpa [he] using h j

/-- The arithmetic inputs to debt payment on any full even tetrahedron. -/
theorem full_even_tetra_debt_bounds (xs : Cube) (w : Fin 256) (hw : tetraWords.contains w.val)
    (hout : ∀ p : Fin 8, bit w.val p.val=0 → multiplicities xs p=0)
    (hfull : ∀ p : Fin 8, bit w.val p.val=1 → 0 < multiplicities xs p)
    (hc : 0 < fibre xs 0) (x y z : Int) (ho : (x+y+z)%2=1) :
    let v := doubledTarget (2*x) (2*y) (2*z)
    ∃ a : Int, 2 ≤ a ∧ (a*a)*(a*a) ≤ (fibre xs 0 : Int) ∧
      fibre xs v ≤ fibre xs 0 ∧ (fibre xs 0 : Int) ≤ a*((fibre xs 0 : Int)-fibre xs v) := by
  let v := doubledTarget (2*x) (2*y) (2*z)
  let ns := multiplicities xs
  let P := tetraProfile w.val
  let m : Fin 4 → Nat := fun i => (ns (P i)).toNat/2
  let H : Fin 4 → Nat := fun i => choosePascal (2*m i) (m i)
  let k := min (min (m 0) (m 1)) (min (m 2) (m 3))
  have heven := tetra_centre_all_even xs w hw hout hc
  have hcount (i : Fin 4) : ns (P i) = 2*(m i : Int) := by
    have hp := heven (P i)
    have hn := multiplicities_nonneg xs (P i)
    change ns (P i) % 2 = 0 at hp
    change 0 ≤ ns (P i) at hn
    unfold m
    omega
  have hm (i : Fin 4) : 1≤m i := by
    have h := hfull (P i) (tetraProfile_inside w hw i)
    have he := hcount i
    change 0 < ns (P i) at h
    omega
  have hmin (i : Fin 4) : k≤m i := by
    rcases finFour i with rfl | rfl | rfl | rfl <;> unfold k <;> omega
  have hk : 1≤k := by
    have h0 := hm 0; have h1 := hm 1; have h2 := hm 2; have h3 := hm 3
    unfold k
    omega
  have hidx : ∃ i : Fin 4, m i=k := by
    have h : m 0=k ∨ m 1=k ∨ m 2=k ∨ m 3=k := by unfold k; omega
    rcases h with h | h | h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  obtain ⟨i,hi⟩ := hidx
  have hzero : admissible ns (0 : Counts) := by
    intro p
    have hp := heven p
    have hn := multiplicities_nonneg xs p
    change 0 ≤ ns p at hn
    simpa [Pi.zero_apply] using (show 0 ≤ ns p ∧ 0 = ns p % 2 by exact ⟨hn,hp.symm⟩)
  have hcprod : fibre xs 0 = product4 H := by
    have hh := tetra_fibre_weight xs w hw hout 0 hzero
    rw [moment_zero, product_on_tetra w hw] at hh
    · rw [hh]
      congr 1
      funext j
      have hm' := hcount j
      change choosePascal (ns (P j)).toNat ((ns (P j)+0)/2).toNat = choosePascal (2*m j) (m j)
      rw [hm']
      have hn : (2*(m j : Int)).toNat=2*m j := by omega
      have hj : ((2*(m j : Int)+0)/2).toNat=m j := by omega
      rw [hn,hj]
    · intro p hp
      have hn := hout p hp
      simp [hn,selectedAt,choosePascal]
  have hg (j : Fin 4) : k+1≤H j := le_trans (by have := hmin j; omega) (even_binomial_growth (m j) (hm j))
  have hg4 : ((k+1)*(k+1))*((k+1)*(k+1)) ≤ fibre xs 0 := by
    rw [hcprod]
    have ht := product4_mono (fun _ => k+1) H hg
    unfold product4 at ht
    have he : ((k+1)*(k+1))*((k+1)*(k+1)) = (k+1)*(k+1)*(k+1)*(k+1) := by ac_rfl
    rw [he]
    exact ht
  have hscaled : (k+1)*fibre xs v ≤ k*fibre xs 0 := by
    by_cases hf : 0 < fibre xs v
    · obtain ⟨d,hd,hmom⟩ := (signed_positive_iff xs v).mp hf
      let B : Fin 4 → Nat := fun j => choosePascal (2*m j) (selectedAt xs d (P j))
      have hmove (j : Fin 4) : selectedAt xs d (P j) ≠ m j := by
        intro he
        have hn := hcount j
        have happ := tetra_doubled_odd_moves_all w hw d x y z ho
          (fun p hp => admissible_off_support _ _ hd p (hout p hp)) hmom (P j) (tetraProfile_inside w hw j)
        have hp := (hd (P j)).2
        obtain ⟨hl, _⟩ := abs_le.mp (hd (P j)).1
        change d (P j) % 2 = ns (P j) % 2 at hp
        change -ns (P j) ≤ d (P j) at hl
        change ((ns (P j)+d (P j))/2).toNat=m j at he
        exact happ (by omega)
      have hB (j : Fin 4) : B j≤H j := le_trans
        (even_binomial_off_centre (m j) _ (hm j) (hmove j))
        (choosePascal_increasing_half _ _ _ (by omega) (by omega))
      have hnear := even_binomial_off_centre (m i) _ (hm i) (hmove i)
      have hr := even_binomial_ratio (m i) (hm i)
      have hBi : (k+1)*B i ≤ k*H i := by
        change (k+1)*choosePascal (2*m i) _ ≤ k*choosePascal (2*m i) (m i)
        rw [← hi, ← hr]
        exact Nat.mul_le_mul_left _ hnear
      have hprod : fibre xs v = product4 B := by
        rw [← hmom, tetra_fibre_weight xs w hw hout d hd, product_on_tetra w hw]
        · congr 1
          funext j
          change choosePascal (ns (P j)).toNat (selectedAt xs d (P j)) = B j
          have he : (ns (P j)).toNat=2*m j := by rw [hcount]; omega
          simp [he,B]
        · intro p hp
          have hn := hout p hp
          have he := admissible_off_support _ _ hd p hn
          simp [selectedAt,hn,he,choosePascal]
      rw [hprod,hcprod]
      exact product4_one_strict_factor B H i k hB hBi
    · have hzero : fibre xs v = 0 := by omega
      simp [hzero]
  refine ⟨(k : Int)+1, by omega, ?_, ?_, ?_⟩
  · exact_mod_cast hg4
  · change fibre xs v ≤ fibre xs 0
    by_contra h
    have hl := Nat.mul_lt_mul_of_pos_left (show fibre xs 0 < fibre xs v by omega) (show 0<k+1 by omega)
    have hb := Nat.mul_le_mul_right (fibre xs 0) (show k≤k+1 by omega)
    omega
  · change (fibre xs 0 : Int) ≤ ((k : Int)+1)*((fibre xs 0 : Int)-fibre xs v)
    have hI : ((k : Int)+1)*(fibre xs v : Int) ≤ (k : Int)*(fibre xs 0 : Int) := by exact_mod_cast hscaled
    grind

#print axioms full_even_tetra_debt_bounds
/-- The pure-side balance on a complete tetrahedron, with no numerical debt premise. -/
theorem full_tetra_pure_side_budget (outside inside : Cube) (w : Fin 256)
    (hw : tetraWords.contains w.val)
    (hout : ∀ p : Fin 8, bit w.val p.val=0 → multiplicities inside p=0)
    (hfull : ∀ p : Fin 8, bit w.val p.val=1 → 0 < multiplicities inside p)
    (ho : outside ≠ []) (hi : inside ≠ [])
    (hside : (oneSide 105 (outside.map cubeScore) ∧ oneSide 150 (inside.map cubeScore)) ∨
      (oneSide 150 (outside.map cubeScore) ∧ oneSide 105 (inside.map cubeScore)))
    (x y z : Int) (hodd : (x+y+z)%2=1)
    (smaller : ∀ ns : Cube, ns.length < outside.length + inside.length → 0 < fibre ns 0 →
        fibre ns (doubledTarget x y z) ≤ fibre ns 0) :
    let v := doubledTarget x y z
    0 ≤ varianceTwice (outside.map cubeScore) (inside.map cubeScore) v +
      2 * pureDeficit (outside.map cubeScore) (inside.map cubeScore) v := by
  have hv : doubledTarget x y z ≠ 0 := by
    intro h
    have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
    norm_num [doubledTarget, Pi.zero_apply] at h0 h1 h2
    omega
  have hdbl : doubledTarget x y z+doubledTarget x y z = doubledTarget (2*x) (2*y) (2*z) := by
    ext j
    rcases finFour j with rfl | rfl | rfl | rfl <;> norm_num [doubledTarget, Pi.add_apply] <;> omega
  apply pure_side_budget _ _ x y z (by simpa using ho) (by simpa using hi) hside hv
  · intro ns hn hc
    exact smaller ns (by simpa using hn) hc
  · intro hc _ _
    rw [hdbl]
    exact full_even_tetra_debt_bounds inside w hw hout hfull hc x y z hodd

#print axioms full_tetra_pure_side_budget
/-- The remaining full-support odd comparison, explicitly reduced to sufficient mixed credit. -/
theorem full_odd_from_mixed_credit (a b : Cube)
    (ha : a ≠ []) (hb : b ≠ [])
    (haSide : oneSide 105 (a.map cubeScore)) (hbSide : oneSide 150 (b.map cubeScore))
    (haOut : ∀ p : Fin 8, bit 105 p.val=0 → multiplicities a p=0)
    (hbOut : ∀ p : Fin 8, bit 150 p.val=0 → multiplicities b p=0)
    (haFull : ∀ p : Fin 8, bit 105 p.val=1 → 0 < multiplicities a p)
    (hbFull : ∀ p : Fin 8, bit 150 p.val=1 → 0 < multiplicities b p)
    (x y z : Int) (hodd : (x+y+z)%2=1) (hc : 0 < fibre (a++b) 0)
    (smaller : ∀ ns : Cube, ns.length < a.length+b.length → 0 < fibre ns 0 →
        fibre ns (doubledTarget x y z) ≤ fibre ns 0)
    (hcredit : (fibre (a++b) 0 : Int) ≤
        (mixedProper (a.map cubeScore) (b.map cubeScore) 0 : Int) -
          mixedProper (a.map cubeScore) (b.map cubeScore) (doubledTarget x y z)) :
    fibre (a++b) (doubledTarget x y z) ≤ fibre (a++b) 0 := by
  have hA := full_tetra_pure_side_budget b a ⟨105,by decide⟩ (by decide) haOut haFull hb ha
      (Or.inr ⟨hbSide,haSide⟩) x y z hodd (fun ns hn h => smaller ns (by omega) h)
  have hB := full_tetra_pure_side_budget a b ⟨150,by decide⟩ (by decide) hbOut hbFull ha hb
      (Or.inl ⟨haSide,hbSide⟩) x y z hodd smaller
  let as := a.map cubeScore
  let bs := b.map cubeScore
  let v := doubledTarget x y z
  have hv : v ≠ 0 := by
    intro h
    have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
    norm_num [v, doubledTarget, Pi.zero_apply] at h0 h1 h2
    omega
  have ha' : as ≠ [] := by simpa [as] using ha
  have hb' : bs ≠ [] := by simpa [bs] using hb
  have hr (t : Score) : fibre (a++b) t = signed (as++bs) t := by simp [as,bs,fibre]
  rw [hr 0, hr v]
  apply maximum_of_local_credit as bs v (by simp [ha']) hv (by simpa only [hr] using hc)
  · change 0 ≤ varianceTwice as bs v + 2*pureDeficit as bs v at hB
    change 0 ≤ varianceTwice bs as v + 2*pureDeficit bs as v at hA
    omega
  · rw [proper_deficit_as_difference as bs ha' hb', ← hr 0]
    exact hcredit

#print axioms full_odd_from_mixed_credit
end
end CF028



















namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section
local instance : DecidableEq Score := Classical.decEq _
local instance : DecidableEq Counts := Classical.decEq _

abbrev ScoreKey := Int × Int × Int × Int

def scoreKey (s : Score) : ScoreKey := (s 0, s 1, s 2, s 3)

theorem scoreKey_eq (s t : Score) : scoreKey s = scoreKey t ↔ s=t := by
  constructor
  · intro h
    have h0 := congrArg Prod.fst h
    have h1 := congrArg (fun k : ScoreKey => k.2.1) h
    have h2 := congrArg (fun k : ScoreKey => k.2.2.1) h
    have h3 := congrArg (fun k : ScoreKey => k.2.2.2) h
    ext i
    rcases finFour i with rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · rintro rfl; rfl

/-- The computable half-cardinality score list, with one entry per labelled choice. -/
def halfKeys (xs : Cube) : List ScoreKey :=
  ((choiceScores (xs.map cubeScore)).filter (fun t => decide (t 3=0))).map scoreKey

theorem sumN_half_selection (scores : List Score) (v : Score) (hv : v 3=0) :
    sumN (scores.filter (fun t => decide (t 3=0))) (fun u => if u=v then 1 else 0) =
      sumN scores (fun u => if u=v then 1 else 0) := by
  induction scores with
  | nil => simp [sumN]
  | cons a xs ih =>
    by_cases h : a 3=0
    · simp only [List.filter_cons, decide_eq_true h, if_true]
      change (if a=v then 1 else 0) + sumN (xs.filter (fun t => decide (t 3=0))) (fun u => if u=v then 1 else 0) =
        (if a=v then 1 else 0) + sumN xs (fun u => if u=v then 1 else 0)
      rw [ih]
    · have hne : a ≠ v := by intro e; exact h (e.symm ▸ hv)
      simp only [List.filter_cons, decide_eq_false h, Bool.false_eq_true, if_false]
      change sumN (xs.filter (fun t => decide (t 3=0))) (fun u => if u=v then 1 else 0) =
        (if a=v then 1 else 0) + sumN xs (fun u => if u=v then 1 else 0)
      rw [if_neg hne, zero_add, ih]

theorem fibre_halfKeys (xs : Cube) (v : Score) (hv : v 3=0) :
    fibre xs v = listMultiplicity (halfKeys xs) (scoreKey v) := by
  unfold fibre halfKeys listMultiplicity
  rw [fibre_counts_labelled_choices, sumN_map, ← sumN_half_selection _ v hv]
  congr 1
  funext u
  simp only [scoreKey_eq]

/-- Membership of a key is necessary for positive multiplicity. -/
theorem multiplicity_of_absent {α : Type} [DecidableEq α] (xs : List α) (a : α) (h : a ∉ xs) :
    listMultiplicity xs a = 0 := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    have he : b≠a := by intro hr; exact h (List.mem_cons.mpr (Or.inl hr.symm))
    have ht : a ∉ xs := fun hx => h (List.mem_cons_of_mem _ hx)
    have hrec : listMultiplicity (b::xs) a = (if b=a then 1 else 0)+listMultiplicity xs a := rfl
    rw [hrec, if_neg he, zero_add, ih ht]

def checkSmallResidue (xs : Cube) (central upper : Nat) : Bool :=
  let keys := halfKeys xs
  let zero : ScoreKey := (0,0,0,0)
  decide (listMultiplicity keys zero=central) &&
    (uniqueSupport keys).all (fun k => if k=zero then true else decide (listMultiplicity keys k≤upper))

theorem checkSmallResidue_sound (xs : Cube) (central upper : Nat)
    (hc : checkSmallResidue xs central upper = true) :
    fibre xs 0=central ∧ ∀ v : Score, v 3=0 → v≠0 → fibre xs v≤upper := by
  have ⟨h0,hbound⟩ := Bool.and_eq_true_iff.mp hc
  constructor
  · rw [fibre_halfKeys xs 0 (by rfl)]
    exact of_decide_eq_true h0
  · intro v hv hne
    rw [fibre_halfKeys xs v hv]
    by_cases hm : scoreKey v ∈ halfKeys xs
    · have hh := List.all_eq_true.mp hbound (scoreKey v) ((mem_uniqueSupport _ _).mpr hm)
      have hn : scoreKey v ≠ (0,0,0,0) := by
        intro h
        exact hne ((scoreKey_eq v 0).mp h)
      exact of_decide_eq_true (by simpa only [if_neg hn] using hh)
    · rw [multiplicity_of_absent _ _ hm]
      omega

def pairResidue (p q : Fin 8) : Cube := [p,p,q,q]
def tripleResidue (p q r : Fin 8) : Cube := [p,p,q,q,r,r]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem pair_residue_table : ∀ p q : Fin 8, p.val<q.val →
    checkSmallResidue (pairResidue p q) 4 1 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem triple_residue_table : ∀ p q r : Fin 8, p.val<q.val → q.val<r.val →
    checkSmallResidue (tripleResidue p q r) 8 2 = true := by decide

/-- The uniform three-quarter reserve for a labelled residue of type 2+2. -/
theorem pair_residue_reserve (p q : Fin 8) (h : p.val<q.val) (v : Score) (hv : v 3=0) (hn : v≠0) :
    4*fibre (pairResidue p q) v + 3*fibre (pairResidue p q) 0 ≤ 4*fibre (pairResidue p q) 0 := by
  have ⟨h0,h1⟩ := checkSmallResidue_sound _ _ _ (pair_residue_table p q h)
  have := h1 v hv hn
  omega

/-- The uniform three-quarter reserve for a labelled residue of type 2+2+2. -/
theorem triple_residue_reserve (p q r : Fin 8) (h : p.val<q.val) (j : q.val<r.val)
    (v : Score) (hv : v 3=0) (hn : v≠0) :
    4*fibre (tripleResidue p q r) v + 3*fibre (tripleResidue p q r) 0 ≤ 4*fibre (tripleResidue p q r) 0 := by
  have ⟨h0,h1⟩ := checkSmallResidue_sound _ _ _ (triple_residue_table p q r h j)
  have := h1 v hv hn
  omega

#print axioms fibre_halfKeys
#print axioms pair_residue_table
#print axioms triple_residue_table
#print axioms pair_residue_reserve
#print axioms triple_residue_reserve
/-- The selected residue is a labelled permutation of a sorted two-profile residue. -/
def isPairResidue (r : List Score) : Prop :=
  ∃ p q : Fin 8, p.val<q.val ∧ r.Perm ((pairResidue p q).map cubeScore)

/-- The selected residue is a labelled permutation of a sorted three-profile residue. -/
def isTripleResidue (r : List Score) : Prop :=
  ∃ p q s : Fin 8, p.val<q.val ∧ q.val<s.val ∧ r.Perm ((tripleResidue p q s).map cubeScore)

theorem residue_credits_disjoint (r : List Score) : isPairResidue r → ¬ isTripleResidue r := by
  rintro ⟨p,q,_,hp⟩ ⟨a,b,c,_,_,ht⟩
  have hp' := hp.length_eq
  have ht' := ht.length_eq
  simp [pairResidue] at hp'
  simp [tripleResidue] at ht'
  omega

private theorem pair_score_reserve (r : List Score) (h : isPairResidue r)
    (v : Score) (hv : v 3=0) (hn : v≠0) :
    4*signed r v + 3*signed r 0 ≤ 4*signed r 0 := by
  obtain ⟨p,q,hpq,hperm⟩ := h
  rw [signed_perm hperm v, signed_perm hperm 0]
  exact pair_residue_reserve p q hpq v hv hn

private theorem triple_score_reserve (r : List Score) (h : isTripleResidue r)
    (v : Score) (hv : v 3=0) (hn : v≠0) :
    4*signed r v + 3*signed r 0 ≤ 4*signed r 0 := by
  obtain ⟨p,q,s,hpq,hqs,hperm⟩ := h
  rw [signed_perm hperm v, signed_perm hperm 0]
  exact triple_residue_reserve p q s hpq hqs v hv hn

/-- Exact sum over the labelled, mixed and proper partitions. -/
def mixedSum (xs ys : List Score) (f : List Score → List Score → Nat) : Nat :=
  withRight xs (fun p => withRight ys (fun q => if p.1=[] ∧ q.1=[] then 0 else f (p.1++q.1) (p.2++q.2)))

theorem mixedSum_add (xs ys : List Score) (f g : List Score → List Score → Nat) :
    mixedSum xs ys (fun a b => f a b + g a b) = mixedSum xs ys f + mixedSum xs ys g := by
  unfold mixedSum
  rw [← withRight_add]
  congr 1
  funext p
  rw [← withRight_add]
  congr 1
  funext q
  by_cases h : p.1=[] ∧ q.1=[] <;> simp [h]

private theorem withRight_zero (xs : List Score) : withRight xs (fun _ => 0) = 0 := by
  unfold withRight
  have he : (fun p : List Score × List Score => if p.2=[] then (0 : Nat) else 0) = fun _ => 0 := by
    funext p
    split <;> rfl
  rw [he,sumN_zero]

theorem mixedSum_scale (xs ys : List Score) (f : List Score → List Score → Nat) (k : Nat) :
    mixedSum xs ys (fun a b => k*f a b) = k*mixedSum xs ys f := by
  induction k with
  | zero =>
    simp only [mixedSum,Nat.zero_mul]
    have he (p : List Score × List Score) :
        (fun q : List Score × List Score => if p.1=[] ∧ q.1=[] then (0 : Nat) else 0) = fun _ => 0 := by
      funext q
      split <;> rfl
    simp only [he,withRight_zero]
  | succ k ih => simp only [Nat.succ_mul, mixedSum_add, ih]

theorem mixedSum_mono (xs ys : List Score) (f g : List Score → List Score → Nat)
    (h : ∀ p ∈ partitions xs, ∀ q ∈ partitions ys, p.2≠[] → q.2≠[] → ¬(p.1=[] ∧ q.1=[]) →
        f (p.1++q.1) (p.2++q.2) ≤ g (p.1++q.1) (p.2++q.2)) :
    mixedSum xs ys f ≤ mixedSum xs ys g := by
  unfold mixedSum
  apply withRight_mono
  intro p hp hpn
  apply withRight_mono
  intro q hq hqn
  by_cases he : p.1=[] ∧ q.1=[]
  · simp [he]
  · simpa only [if_neg he] using h p hp q hq hpn hqn he

noncomputable def pairCredit (a r : List Score) : Nat := by
  classical
  exact if isPairResidue r then 3*(signed a 0*signed r 0) else 0

noncomputable def tripleCredit (a r : List Score) : Nat := by
  classical
  exact if isTripleResidue r then 3*(signed a 0*signed r 0) else 0

def residueMass (v : Score) (a r : List Score) : Nat := signed a 0*signed r v

theorem combined_local_credit (a r : List Score) (v : Score) (hv : v 3=0) (hn : v≠0)
    (hsmall : signed r v ≤ signed r 0) :
    4*residueMass v a r + pairCredit a r + tripleCredit a r ≤ 4*residueMass 0 a r := by
  classical
  by_cases h2 : isPairResidue r
  · have h3 := residue_credits_disjoint r h2
    simp only [pairCredit,tripleCredit,residueMass,if_pos h2,if_neg h3,Nat.add_zero]
    have h := Nat.mul_le_mul_left (signed a 0) (pair_score_reserve r h2 v hv hn)
    rw [Nat.mul_add] at h
    calc
      _ = signed a 0*(4*signed r v)+signed a 0*(3*signed r 0) := by ac_rfl
      _ ≤ signed a 0*(4*signed r 0) := h
      _ = _ := by ac_rfl
  · by_cases h3 : isTripleResidue r
    · simp only [pairCredit,tripleCredit,residueMass,if_neg h2,if_pos h3,Nat.add_zero]
      have h := Nat.mul_le_mul_left (signed a 0) (triple_score_reserve r h3 v hv hn)
      rw [Nat.mul_add] at h
      calc
        _ = signed a 0*(4*signed r v)+signed a 0*(3*signed r 0) := by ac_rfl
        _ ≤ signed a 0*(4*signed r 0) := h
        _ = _ := by ac_rfl
    · simp only [pairCredit,tripleCredit,residueMass,if_neg h2,if_neg h3,Nat.add_zero]
      exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left (signed a 0) hsmall)

/-- The two disjoint weighted reserves inhabit the actual mixed proper budget.
The credit is expressed at scale four and uses the labelled residual weights. -/
theorem mixed_residue_credit (xs ys : List Score) (x y z : Int) (hv : doubledTarget x y z ≠ 0)
    (hs : oneSide 105 xs) (ht : oneSide 150 ys)
    (smaller : ∀ ns : Cube, ns.length < xs.length+ys.length → 0 < fibre ns 0 →
        fibre ns (doubledTarget x y z) ≤ fibre ns 0) :
    let v := doubledTarget x y z
    4*mixedProper xs ys v + mixedSum xs ys pairCredit + mixedSum xs ys tripleCredit ≤
        4*mixedProper xs ys 0 := by
  let v := doubledTarget x y z
  have hv3 : v 3=0 := by rfl
  have h := mixedSum_mono xs ys (fun a r => 4*residueMass v a r+pairCredit a r+tripleCredit a r)
      (fun a r => 4*residueMass 0 a r) (by
        intro p hp q hq hpn hqn hproper
        have ⟨hl, hm⟩ := part_size_and_support xs p hp
        have ⟨hr, hn⟩ := part_size_and_support ys q hq
        have hlen : p.2.length+q.2.length < xs.length+ys.length := by
          by_contra hb
          have h1 : p.1.length=0 := by omega
          have h2 : q.1.length=0 := by omega
          exact hproper ⟨List.length_eq_zero_iff.mp h1, List.length_eq_zero_iff.mp h2⟩
        have hA : oneSide 105 p.2 := fun t h => hs t (hm t (List.mem_append.mpr (Or.inr h)))
        have hB : oneSide 150 q.2 := fun t h => ht t (hn t (List.mem_append.mpr (Or.inr h)))
        exact combined_local_credit (p.1++q.1) (p.2++q.2) v hv3 hv
          (signed_cross_le _ _ x y z _ hpn hqn hA hB hlen smaller))
  rw [mixedSum_add, mixedSum_add, mixedSum_scale, mixedSum_scale] at h
  exact h

#print axioms residue_credits_disjoint
#print axioms combined_local_credit
#print axioms mixed_residue_credit
/-- The middle coefficient dominates every entry of an arbitrary Pascal row. -/
theorem choosePascal_maximum (n k : Nat) : choosePascal n k ≤ choosePascal n (n/2) := by
  by_cases h : k≤n/2
  · exact choosePascal_increasing_half n k (n/2) h (by omega)
  · by_cases hk : k≤n
    · rw [← choosePascal_symmetric n k hk]
      exact choosePascal_increasing_half n (n-k) (n/2) (by omega) (by omega)
    · rw [choosePascal_outside n k (by omega)]
      exact Nat.zero_le _

theorem product8_mono (f g : Fin 8 → Nat) (h : ∀ i, f i≤g i) : product8 f ≤ product8 g :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (h 0) (h 1)) (h 2)) (h 3)) (h 4)) (h 5)) (h 6)) (h 7)

def modalProduct (xs : Cube) : Nat := product8 (fun p =>
  let n := (multiplicities xs p).toNat; choosePascal n (n/2))

/-- Affine independence of the tetrahedron reduces a fibre to at most one occupation. -/
theorem tetra_fibre_modal_upper (xs : Cube) (w : Fin 256) (hw : tetraWords.contains w.val)
    (hout : ∀ p : Fin 8, bit w.val p.val=0 → multiplicities xs p=0) (v : Score) :
    fibre xs v ≤ modalProduct xs := by
  by_cases hv : 0 < fibre xs v
  · obtain ⟨d,hd,hm⟩ := (signed_positive_iff xs v).mp hv
    rw [← hm,tetra_fibre_weight xs w hw hout d hd]
    apply product8_mono
    intro p
    exact choosePascal_maximum _ _
  · have hh : fibre xs v=0 := by omega
    simp [hh]

/-- Convolution over labelled assignments on one part of a concatenation. -/
theorem signed_append_shift (xs ys : List Score) (v : Score) :
    signed (xs++ys) v = shiftSum (signed ys) xs v := by
  induction xs generalizing v with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append,signed,shiftSum,ih]

theorem shiftSum_upper (xs : List Score) (g : Score → Nat) (b : Nat) (h : ∀ v, g v≤b) (v : Score) :
    shiftSum g xs v ≤ 2^xs.length*b := by
  induction xs generalizing v with
  | nil => simpa [shiftSum] using h v
  | cons a xs ih =>
    have hp := Nat.add_le_add (ih (v-a)) (ih (v+a))
    simp only [shiftSum, List.length_cons]
    rw [pow_succ]
    grind

/-- One-sided central mass estimate used before the binomial moment envelope. -/
theorem fibre_append_tetra_upper (a b : Cube) (w : Fin 256) (hw : tetraWords.contains w.val)
    (hout : ∀ p : Fin 8, bit w.val p.val=0 → multiplicities b p=0) (v : Score) :
    fibre (a++b) v ≤ 2^a.length * modalProduct b := by
  simp only [fibre,List.map_append,signed_append_shift]
  have h (t : Score) : signed (b.map cubeScore) t ≤ modalProduct b := tetra_fibre_modal_upper b w hw hout t
  simpa only [List.length_map] using shiftSum_upper (a.map cubeScore) (signed (b.map cubeScore)) _ h v

/-- Modal deviations attain the product of the middle binomial coefficients. -/
theorem modal_occupation_weight (xs : Cube) (d : Counts) (hd : admissible (multiplicities xs) d)
    (hm : ∀ p, |d p|≤multiplicities xs p % 2) : occupationCount xs d = modalProduct xs := by
  rw [occupationCount_binomial xs d hd]
  unfold modalProduct
  congr 1
  funext p
  let n := (multiplicities xs p).toNat
  have hn : (n : Int) = multiplicities xs p := Int.toNat_of_nonneg (multiplicities_nonneg xs p)
  have hp := (hd p).2
  have ⟨hl,hu⟩ := abs_le.mp (hm p)
  have hsel : selectedAt xs d p = n/2 ∨ selectedAt xs d p = n-n/2 := by
    change ((multiplicities xs p + d p)/2).toNat = n/2 ∨
      ((multiplicities xs p + d p)/2).toNat = n-n/2
    omega
  change choosePascal n (selectedAt xs d p) = choosePascal n (n/2)
  rcases hsel with h | h
  · rw [h]
  · rw [h,choosePascal_symmetric n (n/2) (by omega)]

private theorem sumN_one_le {α : Type} (xs : List α) (f : α → Nat) (a : α) (ha : a ∈ xs) :
    f a ≤ sumN xs f := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | h
    · change _ ≤ f a + sumN xs f
      omega
    · have hsum := ih h
      change _ ≤ f x + sumN xs f
      omega

private theorem sumN_two_le {α : Type} (xs : List α) (f : α → Nat) (a b : α)
    (ha : a ∈ xs) (hb : b ∈ xs) (hne : a≠b) : f a + f b ≤ sumN xs f := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | h1
    · have h : b ∈ xs := (List.mem_cons.mp hb).resolve_left hne.symm
      have hh := sumN_one_le xs f b h
      change _ ≤ f a + sumN xs f
      omega
    · rcases List.mem_cons.mp hb with rfl | h2
      · have hh := sumN_one_le xs f a h1
        change _ ≤ f b + sumN xs f
        omega
      · have hh := ih h1 h2
        change _ ≤ f x + sumN xs f
        omega

/-- The two explicit mixed-word modes contribute two copies of the central modal product. -/
theorem central_two_modal_weights (xs : Cube)
    (he : evenWord (parityBits (multiplicities xs)) && !(tetraWords.contains (parityBits (multiplicities xs))))
    (ho : ∃ p, multiplicities xs p % 2=1) : 2*modalProduct xs ≤ fibre xs 0 := by
  obtain ⟨d,hd,hn,hc,hcn,hne,hm⟩ := modal_opposites (multiplicities xs) (multiplicities_nonneg xs) he ho
  let ds := uniqueSupport (choiceDeviations xs)
  let W : Counts → Nat := fun z => if moment z=0 then
    product8 (fun p => choosePascal (multiplicities xs p).toNat (selectedAt xs z p)) else 0
  have hd' : d ∈ ds := (mem_uniqueSupport _ _).mpr ((labelled_occupation_admissible xs d).mpr hd)
  have hn' : -d ∈ ds := (mem_uniqueSupport _ _).mpr ((labelled_occupation_admissible xs (-d)).mpr hn)
  have h := sumN_two_le ds W d (-d) hd' hn' hne
  have hdW : W d = modalProduct xs := by
    unfold W
    rw [if_pos hc, ← occupationCount_binomial xs d hd]
    exact modal_occupation_weight xs d hd hm
  have hnW : W (-d) = modalProduct xs := by
    unfold W
    rw [if_pos hcn, ← occupationCount_binomial xs (-d) hn]
    apply modal_occupation_weight xs (-d) hn
    intro p
    simpa only [Pi.neg_apply, abs_neg] using hm p
  rw [hdW,hnW] at h
  rw [fibre_weighted_occupations]
  change 2*modalProduct xs ≤ sumN ds W
  omega

#print axioms choosePascal_maximum
#print axioms fibre_append_tetra_upper
#print axioms modal_occupation_weight
#print axioms central_two_modal_weights
/-- Central binomial coefficients in the even and the following odd row. -/
def evenMiddle (m : Nat) := choosePascal (2*m) m
def oddMiddle (m : Nat) := choosePascal (2*m+1) m

theorem even_odd_middle (m : Nat) : evenMiddle (m+1) = 2*oddMiddle m := by
  have hw := choosePascal_weight (2*m+1) m
  unfold evenMiddle oddMiddle
  have he : 2*(m+1)=2*m+1+1 := by omega
  rw [he]
  apply Nat.eq_of_mul_eq_mul_left (show 0<m+1 by omega)
  rw [hw]
  grind

theorem even_middle_recurrence (m : Nat) (hm : 1≤m) :
    (m+1)*evenMiddle (m+1) = 2*(2*m+1)*evenMiddle m := by
  have hr := even_binomial_ratio m hm
  have he : m-1+1=m := by omega
  have hp : choosePascal (2*m+1) (m-1+1) = choosePascal (2*m) (m-1)+choosePascal (2*m) (m-1+1) := rfl
  rw [he] at hp
  rw [even_odd_middle]
  unfold oddMiddle evenMiddle
  rw [hp]
  have h2 : (m+1)*(2*(choosePascal (2*m) (m-1)+choosePascal (2*m) m)) =
      2*((m+1)*choosePascal (2*m) (m-1)+(m+1)*choosePascal (2*m) m) := by grind
  rw [h2,hr]
  grind

theorem even_middle_square_bound (m : Nat) (hm : 1≤m) :
    (2^(2*m))^2 ≤ 4*m*(evenMiddle m)^2 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : m=0
    · subst m
      decide
    · have hpos : 1≤m := by omega
      have hI := ih hpos
      let a : Nat := 2^(2*m)
      let b := evenMiddle m
      let c := evenMiddle (m+1)
      let k := m+1
      let t := 2*m+1
      have hr : k*c=2*t*b := even_middle_recurrence m hpos
      have hp : 2^(2*(m+1))=4*a := by
        unfold a
        rw [show 2*(m+1) = 2*m+2 by omega, pow_add]
        norm_num; ac_rfl
      change a^2 ≤ 4*m*b^2 at hI
      rw [hp]
      change (4*a)^2 ≤ 4*k*c^2
      have hk : 0<k := by unfold k; omega
      apply Nat.le_of_mul_le_mul_left (c := k*k) _ (Nat.mul_pos hk hk)
      have ht : 4*m*k≤t*t := by
        unfold k t
        have he : (2*m+1)*(2*m+1)=4*m*(m+1)+1 := by grind
        omega
      calc
        (k*k)*(4*a)^2 = (16*(k*k))*a^2 := by grind
        _ ≤ (16*(k*k))*(4*m*b^2) := Nat.mul_le_mul_left _ hI
        _ = (16*k*b^2)*(4*m*k) := by grind
        _ ≤ (16*k*b^2)*(t*t) := Nat.mul_le_mul_left _ ht
        _ = 4*k*(2*t*b)^2 := by grind
        _ = 4*k*(k*c)^2 := by rw [hr]
        _ = (k*k)*(4*k*c^2) := by grind

/-- Fourth-power envelope on even, positive multiplicities, with denominators cleared. -/
theorem even_middle_fourth_bound (m : Nat) (hm : 1≤m) :
    (2^(2*m))^4 ≤ (16+32*(m*m-1))*(evenMiddle m)^4 := by
  have hs := even_middle_square_bound m hm
  have hsq := Nat.mul_le_mul hs hs
  have hmul : 1 ≤ m*m := by
    simpa using Nat.mul_le_mul hm hm
  have hcoeff : (4*m)^2 ≤ 16+32*(m*m-1) := by
    have he : (4*m)^2 = 16*(m*m) := by grind
    omega
  calc
    (2^(2*m))^4 = (2^(2*m))^2 * (2^(2*m))^2 := by grind
    _ ≤ (4*m*(evenMiddle m)^2)*(4*m*(evenMiddle m)^2) := hsq
    _ = (4*m)^2*(evenMiddle m)^4 := by grind
    _ ≤ _ := Nat.mul_le_mul_right _ hcoeff

/-- Fourth-power envelope on odd multiplicities, including n=1. -/
theorem odd_middle_fourth_bound (m : Nat) :
    (2^(2*m+1))^4 ≤ (16+32*(m*(m+1)))*(oddMiddle m)^4 := by
  have hs := even_middle_square_bound (m+1) (by omega)
  have hp : 2^(2*(m+1))=2*2^(2*m+1) := by
    rw [show 2*(m+1)=(2*m+1)+1 by omega,pow_succ]
    ac_rfl
  rw [hp,even_odd_middle] at hs
  have he : (2^(2*m+1))^2 ≤ 4*(m+1)*(oddMiddle m)^2 := by
    apply Nat.le_of_mul_le_mul_left (c:=4) _ (by decide)
    calc
      4*(2^(2*m+1))^2 = (2*2^(2*m+1))^2 := by grind
      _ ≤ 4*(m+1)*(2*oddMiddle m)^2 := hs
      _ = 4*(4*(m+1)*(oddMiddle m)^2) := by grind
  have hcoeff : (4*(m+1))^2 ≤ 16+32*(m*(m+1)) := by
    have heq : (4*(m+1))^2+16*(m*m) = 16+32*(m*(m+1)) := by grind
    omega
  calc
    (2^(2*m+1))^4 = (2^(2*m+1))^2 * (2^(2*m+1))^2 := by grind
    _ ≤ (4*(m+1)*(oddMiddle m)^2)*(4*(m+1)*(oddMiddle m)^2) := Nat.mul_le_mul he he
    _ = (4*(m+1))^2*(oddMiddle m)^4 := by grind
    _ ≤ _ := Nat.mul_le_mul_right _ hcoeff

#print axioms even_middle_recurrence
#print axioms even_middle_fourth_bound
#print axioms odd_middle_fourth_bound
private theorem partition_sum_cons (a : Score) (xs : List Score)
    (g : List Score × List Score → Nat) :
    sumN (partitions (a::xs)) g =
      sumN (partitions xs) (fun p => g (a::p.1,p.2)) +
      sumN (partitions xs) (fun p => g (p.1,a::p.2)) := by
  simp only [partitions,sumN_append,sumN_map]

/-- The four labelled classes can be enumerated first by retained/removed
or first by selected/unselected, with exactly the same weight. The arguments of
`g` are retained-selected, retained-unselected, removed-selected, removed-unselected. -/
theorem marked_choices_double_count (xs : List Score)
    (g : List Score → List Score → List Score → List Score → Nat) :
    sumN (partitions xs) (fun p => sumN (partitions p.1) (fun k =>
      sumN (partitions p.2) (fun r => g k.1 k.2 r.1 r.2))) =
    sumN (partitions xs) (fun p => sumN (partitions p.1) (fun k =>
      sumN (partitions p.2) (fun r => g k.1 r.1 k.2 r.2))) := by
  induction xs generalizing g with
  | nil => simp [partitions,sumN]
  | cons a xs ih =>
    simp only [partition_sum_cons,sumN_add]
    rw [ih (fun l m n q => g (a::l) m n q),
        ih (fun l m n q => g l (a::m) n q),
        ih (fun l m n q => g l m (a::n) q),
        ih (fun l m n q => g l m n (a::q))]
    ac_rfl

#print axioms marked_choices_double_count
/-- The nonnegative part of `floor(n²/4) - 1_{n even}` for positive n. -/
def middleCharge (n : Nat) : Nat :=
  let m := n/2
  if n%2=0 then m*m-1 else m*(m+1)

def middleCoeff (n : Nat) : Nat := choosePascal n (n/2)

theorem middle_fourth_envelope (n : Nat) (hn : 0<n) :
    (2^n)^4 ≤ (16+32*middleCharge n)*(middleCoeff n)^4 := by
  let m := n/2
  by_cases h : n%2=0
  · have he : n=2*m := by unfold m; omega
    have hm : 1≤m := by omega
    have hg : middleCharge n=m*m-1 := by simp [middleCharge,h,m]
    have hb : middleCoeff n=evenMiddle m := by unfold middleCoeff evenMiddle; rw [← he]
    rw [hg,hb]
    conv_lhs => rw [he]
    exact even_middle_fourth_bound m hm
  · have he : n=2*m+1 := by unfold m; omega
    have hg : middleCharge n=m*(m+1) := by simp [middleCharge,h,m]
    have hb : middleCoeff n=oddMiddle m := by unfold middleCoeff oddMiddle; rw [← he]
    rw [hg,hb]
    conv_lhs => rw [he]
    exact odd_middle_fourth_bound m

private theorem four_nat (a b c d : Nat) : 4*(a*b*c*d) ≤ a^4+b^4+c^4+d^4 := by
  have h (x y z w : Int) : 4*(x*y*z*w) ≤ x^4+y^4+z^4+w^4 := by
    have h1 := int_square_nonneg (x*x-y*y)
    have h2 := int_square_nonneg (z*z-w*w)
    have h3 := int_square_nonneg (x*y-z*w)
    have hh := Int.add_nonneg (Int.add_nonneg h1 h2) (Int.add_nonneg h3 h3)
    have he : x^4+y^4+z^4+w^4-4*(x*y*z*w) =
        (x*x-y*y)*(x*x-y*y)+(z*z-w*w)*(z*z-w*w)+
        ((x*y-z*w)*(x*y-z*w)+(x*y-z*w)*(x*y-z*w)) := by grind
    omega
  exact_mod_cast h (a : Int) (b : Int) (c : Int) (d : Int)

/-- Four-factor AM–GM applied after clearing a shared denominator. -/
theorem four_ratio_bound (a b c d h i j k A B C D : Nat)
    (hh : 0<h) (hi : 0<i) (hj : 0<j) (hk : 0<k)
    (ha : a^4≤A*h^4) (hb : b^4≤B*i^4) (hc : c^4≤C*j^4) (hd : d^4≤D*k^4) :
    4*(a*b*c*d)≤(A+B+C+D)*(h*i*j*k) := by
  let U := h*i*j*k
  have hU : 0 < U := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hh hi) hj) hk
  have one (u f g x e : Nat) (hf : u^4≤e*f^4) (he : f*g=x) : (u*g)^4≤e*x^4 := by
    calc
      (u*g)^4 = u^4*g^4 := by grind
      _ ≤ (e*f^4)*g^4 := Nat.mul_le_mul_right _ hf
      _ = e*(f*g)^4 := by grind
      _ = _ := by rw [he]
  have t0 := one a h (i*j*k) U A ha (by unfold U; ac_rfl)
  have t1 := one b i (h*j*k) U B hb (by unfold U; ac_rfl)
  have t2 := one c j (h*i*k) U C hc (by unfold U; ac_rfl)
  have t3 := one d k (h*i*j) U D hd (by unfold U; ac_rfl)
  apply Nat.le_of_mul_le_mul_left (c := U^3) _ (Nat.pow_pos hU)
  calc
    U^3*(4*(a*b*c*d)) = 4*((a*(i*j*k))*(b*(h*j*k))*(c*(h*i*k))*(d*(h*i*j))) := by
      unfold U
      grind
    _ ≤ (a*(i*j*k))^4+(b*(h*j*k))^4+(c*(h*i*k))^4+(d*(h*i*j))^4 := four_nat _ _ _ _
    _ ≤ A*U^4+B*U^4+C*U^4+D*U^4 := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add t0 t1) t2) t3
    _ = U^3*((A+B+C+D)*U) := by grind

private def sum8 (f : Fin 8 → Nat) : Nat := f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7

private theorem count_cons_nat (xs : Cube) (p i : Fin 8) :
    (multiplicities (p::xs) i).toNat = (multiplicities xs i).toNat+(if i=p then 1 else 0) := by
  have h := multiplicities_nonneg xs i
  by_cases he : i=p
  · subst i
    simp only [multiplicities,Pi.add_apply,unitProfile,if_true]
    omega
  · simp [multiplicities,unitProfile,he]

theorem multiplicities_total (xs : Cube) : sum8 (fun p => (multiplicities xs p).toNat) = xs.length := by
  have hw : ∀ p : Fin 8, sum8 (fun i => if i=p then 1 else 0)=1 := by decide
  induction xs with
  | nil => decide
  | cons p xs ih =>
    calc
      sum8 (fun i => (multiplicities (p::xs) i).toNat) =
          sum8 (fun i => (multiplicities xs i).toNat) + sum8 (fun i => if i=p then 1 else 0) := by
        unfold sum8
        simp only [count_cons_nat]
        ac_rfl
      _ = (p::xs).length := by rw [ih, hw]; rfl
def tetraCharge (xs : Cube) (w : Nat) : Nat :=
  let f := fun i : Fin 4 => middleCharge (multiplicities xs (tetraProfile w i)).toNat
  f 0+f 1+f 2+f 3

private theorem middleCoeff_pos (n : Nat) : 0 < middleCoeff n := by
  have h := choosePascal_increasing_half n 0 (n/2) (by omega) (by omega)
  rw [choosePascal_zero] at h
  exact h

/-- The explicit tetrahedral envelope on the number of labelled assignments. -/
theorem full_tetra_assignment_bound (xs : Cube) (w : Fin 256) (hw : tetraWords.contains w.val)
    (hout : ∀ p : Fin 8, bit w.val p.val=0 → multiplicities xs p=0)
    (hfull : ∀ p : Fin 8, bit w.val p.val=1 → 0 < multiplicities xs p) :
    2^xs.length ≤ (16+8*tetraCharge xs w.val)*modalProduct xs := by
  let n : Fin 4 → Nat := fun i => (multiplicities xs (tetraProfile w.val i)).toNat
  have hn (i : Fin 4) : 0<n i := by
    have hp := hfull (tetraProfile w.val i) (tetraProfile_inside w hw i)
    unfold n
    omega
  have hA : 2^xs.length = product4 (fun i => 2^(n i)) := by
    rw [← multiplicities_total xs]
    have he : 2^(sum8 (fun p => (multiplicities xs p).toNat)) =
        product8 (fun p => 2^(multiplicities xs p).toNat) := by simp only [sum8,product8,pow_add]
    rw [he]
    exact product_on_tetra w hw _ (fun p hp => by simp [hout p hp])
  have hH : modalProduct xs = product4 (fun i => middleCoeff (n i)) := by
    unfold modalProduct
    rw [product_on_tetra w hw]
    · rfl
    · intro p hp
      simp [hout p hp,choosePascal]
  let g := fun i : Fin 4 => 16+32*middleCharge (n i)
  have hh (i : Fin 4) : (2^(n i))^4≤g i*(middleCoeff (n i))^4 := middle_fourth_envelope _ (hn i)
  have hp := four_ratio_bound (2^(n 0)) (2^(n 1)) (2^(n 2)) (2^(n 3))
    (middleCoeff (n 0)) (middleCoeff (n 1)) (middleCoeff (n 2)) (middleCoeff (n 3))
    (g 0) (g 1) (g 2) (g 3) (middleCoeff_pos _) (middleCoeff_pos _) (middleCoeff_pos _) (middleCoeff_pos _)
    (hh 0) (hh 1) (hh 2) (hh 3)
  change 4*product4 (fun i => 2^(n i)) ≤ (g 0+g 1+g 2+g 3)*product4 (fun i => middleCoeff (n i)) at hp
  rw [← hA,← hH] at hp
  have he : g 0+g 1+g 2+g 3=4*(16+8*tetraCharge xs w.val) := by
    change (16+32*middleCharge (n 0))+(16+32*middleCharge (n 1))+
      (16+32*middleCharge (n 2))+(16+32*middleCharge (n 3)) =
        4*(16+8*(middleCharge (n 0)+middleCharge (n 1)+middleCharge (n 2)+middleCharge (n 3)))
    omega
  rw [he,Nat.mul_assoc] at hp
  exact Nat.le_of_mul_le_mul_left hp (by decide)

/-- The explicit bound applies to the actual labelled central fibre. -/
theorem central_fibre_tetra_envelope (a b : Cube) (wa wb : Fin 256)
    (hwa : tetraWords.contains wa.val) (hwb : tetraWords.contains wb.val)
    (hao : ∀ p : Fin 8, bit wa.val p.val=0 → multiplicities a p=0)
    (hbo : ∀ p : Fin 8, bit wb.val p.val=0 → multiplicities b p=0)
    (haf : ∀ p : Fin 8, bit wa.val p.val=1 → 0 < multiplicities a p) :
    fibre (a++b) 0 ≤ (16+8*tetraCharge a wa.val)*(modalProduct a*modalProduct b) := by
  calc
    fibre (a++b) 0 ≤ 2^a.length * modalProduct b := fibre_append_tetra_upper a b wb hwb hbo 0
    _ ≤ ((16+8*tetraCharge a wa.val)*modalProduct a)*modalProduct b :=
      Nat.mul_le_mul_right _ (full_tetra_assignment_bound a wa hwa hao haf)
    _ = _ := by rw [Nat.mul_assoc]

#print axioms middle_fourth_envelope
#print axioms four_ratio_bound
#print axioms full_tetra_assignment_bound
#print axioms central_fibre_tetra_envelope
/-- The marked occurrences are the right part of a labelled partition;
their prescribed distinct profiles are `wanted`. -/
def markCount (xs wanted : List Score) : Nat := by
  classical
  exact sumN (partitions xs) (fun p => if p.2.Perm wanted then 1 else 0)

def markProduct (xs wanted : List Score) : Nat := (wanted.map (listMultiplicity xs)).prod

private theorem markProduct_perm (xs : List Score) {a b : List Score} (h : a.Perm b) :
    markProduct xs a = markProduct xs b := by
  induction h with
  | nil => rfl
  | cons p h ih => exact congrArg (fun z => listMultiplicity xs p*z) ih
  | swap p q w =>
    simp only [markProduct,List.map_cons,List.prod_cons]
    ac_rfl
  | trans p q hp hq => exact hp.trans hq

private theorem markProduct_unchanged (a : Score) (xs wanted : List Score) (h : a ∉ wanted) :
    markProduct (a::xs) wanted = markProduct xs wanted := by
  induction wanted with
  | nil => rfl
  | cons b wanted ih =>
    have he : a≠b := by intro e; exact h (List.mem_cons.mpr (Or.inl e))
    have hn : a ∉ wanted := fun ha => h (List.mem_cons_of_mem _ ha)
    have hh : listMultiplicity (a::xs) b = listMultiplicity xs b := by
      change (if a=b then 1 else 0)+listMultiplicity xs b = listMultiplicity xs b
      simp [he]
    change listMultiplicity (a::xs) b*markProduct (a::xs) wanted =
      listMultiplicity xs b*markProduct xs wanted
    rw [hh,ih hn]

/-- Exact product of counts for removing one occurrence of each distinct profile. -/
theorem markCount_product (xs wanted : List Score) (hw : wanted.Nodup) :
    markCount xs wanted = markProduct xs wanted := by
  classical
  induction xs generalizing wanted with
  | nil =>
    cases wanted with
    | nil => simp [markCount,markProduct,partitions,sumN]
    | cons a t =>
      have hn : ¬ ([] : List Score).Perm (a::t) := by
        intro h
        have hl := h.length_eq
        simp at hl
      simp [markCount,markProduct,partitions,listMultiplicity,sumN,hn]
  | cons a xs ih =>
    have hsplit : markCount (a::xs) wanted = markCount xs wanted +
        sumN (partitions xs) (fun p => if (a::p.2).Perm wanted then 1 else 0) := by
      simp only [markCount,partition_sum_cons]
    rw [hsplit]
    by_cases h : a ∈ wanted
    · have hperm := List.perm_cons_erase h
      have he (r : List Score) : (a::r).Perm wanted ↔ r.Perm (wanted.erase a) := by
        exact ⟨fun hp => (hp.trans hperm).cons_inv, fun hp => (hp.cons a).trans hperm.symm⟩
      simp only [he]
      change markCount xs wanted + markCount xs (wanted.erase a) = _
      rw [ih _ hw, ih _ (hw.erase a), markProduct_perm xs hperm, markProduct_perm (a::xs) hperm]
      change listMultiplicity xs a * markProduct xs (wanted.erase a) + markProduct xs (wanted.erase a) =
        listMultiplicity (a::xs) a * markProduct (a::xs) (wanted.erase a)
      rw [markProduct_unchanged a xs _ hw.not_mem_erase]
      have hh : listMultiplicity (a::xs) a = 1+listMultiplicity xs a := by
        change (if a=a then 1 else 0)+listMultiplicity xs a = 1+listMultiplicity xs a
        simp
      rw [hh,Nat.add_mul,Nat.one_mul,Nat.add_comm]
    · have he (p : List Score × List Score) : ¬ (a::p.2).Perm wanted := fun hp =>
        h (hp.subset (List.mem_cons_self ..))
      simp only [if_neg (he _),sumN_zero,Nat.add_zero,ih _ hw,markProduct_unchanged a xs wanted h]

/-- The product formula for marking balanced removals from the two complementary selections. -/
theorem balanced_marks_product (selected unselected wanted : List Score) (hw : wanted.Nodup) :
    markCount selected wanted * markCount unselected wanted =
      (wanted.map (fun p => listMultiplicity selected p * listMultiplicity unselected p)).prod := by
  rw [markCount_product _ _ hw, markCount_product _ _ hw]
  unfold markProduct
  induction wanted with
  | nil => simp
  | cons p qs ih =>
    have hq := (List.nodup_cons.mp hw).2
    simp only [List.map_cons,List.prod_cons]
    rw [← ih hq]
    ac_rfl

#print axioms markCount_product
#print axioms balanced_marks_product
private theorem sumN_perm {α : Type} {xs ys : List α} (hp : xs.Perm ys) (f : α → Nat) :
    sumN xs f = sumN ys f := by
  induction hp with
  | nil => rfl
  | cons a h ih => exact congrArg (fun n => f a+n) ih
  | swap a b xs =>
    simp only [sumN,List.map_cons,List.sum_cons]
    ac_rfl
  | trans p q hp hq => exact hp.trans hq

private theorem sumN_nodup_subset (xs ys : List Score) (f : Score → Nat)
    (hn : xs.Nodup) (hs : ∀ a ∈ xs, a ∈ ys) : sumN xs f ≤ sumN ys f := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    have ha := hs a (List.mem_cons_self ..)
    have hp := List.perm_cons_erase ha
    rw [sumN_perm hp f]
    change f a+sumN xs f ≤ f a+sumN (ys.erase a) f
    apply Nat.add_le_add_left
    have ⟨hna,hnx⟩ := List.nodup_cons.mp hn
    apply ih _ hnx
    intro t ht
    exact (List.mem_erase_of_ne (by intro h; exact hna (h ▸ ht))).mpr (hs t (List.mem_cons_of_mem _ ht))

private theorem sumN_zero_filter (xs : List Score) (s : Score → Bool) (f : Score → Nat)
    (hz : ∀ v, s v = false → f v=0) : sumN (xs.filter s) f = sumN xs f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : s a with
    | false =>
      simp only [List.filter_cons,h,Bool.false_eq_true,if_false]
      change _ = f a+sumN xs f
      rw [hz a h,zero_add,ih]
    | true =>
      simp only [List.filter_cons,h,if_true]
      change f a+sumN (xs.filter s) f = f a+sumN xs f
      rw [ih]

private theorem nodup_map_score (g : Score → Score) (hg : Function.Injective g)
    (xs : List Score) (hx : xs.Nodup) : (xs.map g).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨hn,hs⟩ := List.nodup_cons.mp hx
    apply List.nodup_cons.mpr
    refine ⟨?_,ih hs⟩
    intro hm
    obtain ⟨b,hb,he⟩ := List.mem_map.mp hm
    exact hn (hg he ▸ hb)

/-- The shift sum expands to the score enumerator of the labelled choices. -/
theorem shiftSum_choiceScores (xs : List Score) (g : Score → Nat) (t : Score) :
    shiftSum g xs t = sumN (choiceScores xs) (fun u => g (t-u)) := by
  induction xs generalizing t with
  | nil => simp [shiftSum,choiceScores,sumN]
  | cons a xs ih =>
    simp only [shiftSum,choiceScores,sumN_append,sumN_map,ih]
    have h1 (u : Score) : t-(u+a)=t-a-u := by ext i; simp only [Pi.sub_apply,Pi.add_apply]; omega
    have h2 (u : Score) : t-(u-a)=t+a-u := by ext i; simp only [Pi.sub_apply,Pi.add_apply]; omega
    simp only [h1,h2]

def distinctScores (xs : List Score) : List Score := uniqueSupport (choiceScores xs)

theorem signed_autocorrelation (xs : List Score) (v : Score) :
    signed (xs++xs) v = sumN (distinctScores xs) (fun u => signed xs u*signed xs (v-u)) := by
  rw [signed_append_shift, shiftSum_choiceScores, sumN_by_uniqueSupport]
  unfold distinctScores
  apply Nat.le_antisymm <;> apply sumN_mono <;> intro t _ <;>
    rw [fibre_counts_labelled_choices xs t] <;> rfl

private theorem sumZ_cast_nat (xs : List Score) (f : Score → Nat) :
    sumZ xs (fun x => (f x : Int)) = (sumN xs f : Int) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (f a : Int)+sumZ xs _ = ((f a+sumN xs f : Nat) : Int)
    rw [Nat.cast_add,ih]

private theorem cauchy_nat (xs : List Score) (f g : Score → Nat) :
    (sumN xs (fun t => f t*g t))^2 ≤ sumN xs (fun t => f t*f t)*sumN xs (fun t => g t*g t) := by
  have h := cauchy_labelled xs (fun t => (f t : Int)) (fun t => (g t : Int))
  simp only [← Nat.cast_mul, sumZ_cast_nat] at h
  exact_mod_cast h

/-- A doubled labelled configuration has its largest fibre at the centre, for every score. -/
theorem signed_doubled_centre (xs : List Score) (v : Score) : signed (xs++xs) v ≤ signed (xs++xs) 0 := by
  let S := distinctScores xs
  let f := signed xs
  let g : Score → Score := fun t => v-t
  let T := (S.map g).filter (fun t => decide (t∈S))
  have hf (t : Score) (h : t ∉ S) : f t=0 := by
    change signed xs t=0
    rw [fibre_counts_labelled_choices]
    exact multiplicity_of_absent _ _ (fun ht => h ((mem_uniqueSupport _ _).mpr ht))
  have hg : Function.Injective g := by
    intro a b he
    ext i
    have h := congrFun he i
    change v i-a i=v i-b i at h
    omega
  have hn : T.Nodup := List.Nodup.sublist (List.filter_sublist ..) (nodup_map_score g hg S (nodup_uniqueSupport _))
  have hs : ∀ t ∈ T, t∈S := by
    intro t ht
    exact of_decide_eq_true (List.mem_filter.mp ht).2
  have hnorm : sumN S (fun u => f (v-u)*f (v-u)) ≤ sumN S (fun u => f u*f u) := by
    have hT := sumN_nodup_subset T S (fun u => f u*f u) hn hs
    have hz (u : Score) (h : decide (u∈S)=false) : f u*f u=0 := by
      have hm : u ∉ S := by intro hmem; simp [hmem] at h
      simp [hf u hm]
    unfold T at hT
    rw [sumN_zero_filter _ _ _ hz, sumN_map] at hT
    exact hT
  have h0 : signed (xs++xs) 0 = sumN S (fun u => f u*f u) := by
    rw [signed_autocorrelation]
    simp only [zero_sub,signed_complement]
    rfl
  have h := cauchy_nat S f (fun u => f (v-u))
  have hcor : signed (xs++xs) v = sumN S (fun u => f u*f (v-u)) := signed_autocorrelation xs v
  have hsq : signed (xs++xs) v ^ 2 ≤ signed (xs++xs) 0 ^ 2 := by
    rw [hcor,h0]
    exact le_trans h (by rw [pow_two]; exact Nat.mul_le_mul_left _ hnorm)
  by_contra hb
  have hh := Nat.pow_lt_pow_left (show signed (xs++xs) 0 < signed (xs++xs) v by omega) (by decide : 2≠0)
  omega

#print axioms signed_autocorrelation
#print axioms signed_doubled_centre
/-- The arithmetic multiplicities coincide with ordinary list counts. -/
theorem multiplicities_count (xs : Cube) (p : Fin 8) :
    (xs.count p : Int) = multiplicities xs p := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : a=p
    · subst a
      rw [List.count_cons_self, Nat.cast_add, ih]
      simp [multiplicities,unitProfile]
    · rw [List.count_cons_of_ne h, ih]
      simp [multiplicities,unitProfile,Ne.symm h]

def halfCopies (xs : Cube) : Cube :=
  List.replicate (xs.count 0 / 2) 0 ++ List.replicate (xs.count 1 / 2) 1 ++
  List.replicate (xs.count 2 / 2) 2 ++ List.replicate (xs.count 3 / 2) 3 ++
  List.replicate (xs.count 4 / 2) 4 ++ List.replicate (xs.count 5 / 2) 5 ++
  List.replicate (xs.count 6 / 2) 6 ++ List.replicate (xs.count 7 / 2) 7

theorem halfCopies_count (xs : Cube) (p : Fin 8) : (halfCopies xs).count p = xs.count p / 2 := by
  have h01 : (0 : Fin 8) ≠ 1 := by decide
  have h02 : (0 : Fin 8) ≠ 2 := by decide
  have h03 : (0 : Fin 8) ≠ 3 := by decide
  have h04 : (0 : Fin 8) ≠ 4 := by decide
  have h05 : (0 : Fin 8) ≠ 5 := by decide
  have h06 : (0 : Fin 8) ≠ 6 := by decide
  have h07 : (0 : Fin 8) ≠ 7 := by decide
  have h12 : (1 : Fin 8) ≠ 2 := by decide
  have h13 : (1 : Fin 8) ≠ 3 := by decide
  have h14 : (1 : Fin 8) ≠ 4 := by decide
  have h15 : (1 : Fin 8) ≠ 5 := by decide
  have h16 : (1 : Fin 8) ≠ 6 := by decide
  have h17 : (1 : Fin 8) ≠ 7 := by decide
  have h23 : (2 : Fin 8) ≠ 3 := by decide
  have h24 : (2 : Fin 8) ≠ 4 := by decide
  have h25 : (2 : Fin 8) ≠ 5 := by decide
  have h26 : (2 : Fin 8) ≠ 6 := by decide
  have h27 : (2 : Fin 8) ≠ 7 := by decide
  have h34 : (3 : Fin 8) ≠ 4 := by decide
  have h35 : (3 : Fin 8) ≠ 5 := by decide
  have h36 : (3 : Fin 8) ≠ 6 := by decide
  have h37 : (3 : Fin 8) ≠ 7 := by decide
  have h45 : (4 : Fin 8) ≠ 5 := by decide
  have h46 : (4 : Fin 8) ≠ 6 := by decide
  have h47 : (4 : Fin 8) ≠ 7 := by decide
  have h56 : (5 : Fin 8) ≠ 6 := by decide
  have h57 : (5 : Fin 8) ≠ 7 := by decide
  have h67 : (6 : Fin 8) ≠ 7 := by decide
  rcases finEight p with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [halfCopies, List.count_append, List.count_replicate, beq_iff_eq,
      h01, h01.symm, h02, h02.symm, h03, h03.symm, h04, h04.symm, h05, h05.symm, h06, h06.symm, h07, h07.symm, h12, h12.symm, h13, h13.symm, h14, h14.symm, h15, h15.symm, h16, h16.symm, h17, h17.symm, h23, h23.symm, h24, h24.symm, h25, h25.symm, h26, h26.symm, h27, h27.symm, h34, h34.symm, h35, h35.symm, h36, h36.symm, h37, h37.symm, h45, h45.symm, h46, h46.symm, h47, h47.symm, h56, h56.symm, h57, h57.symm, h67, h67.symm, if_false, if_true, Nat.zero_add, Nat.add_zero]

theorem all_even_permutation (xs : Cube) (h : ∀ p, multiplicities xs p % 2=0) :
    xs.Perm (halfCopies xs++halfCopies xs) := by
  apply List.perm_iff_count.mpr
  intro p
  rw [List.count_append,halfCopies_count]
  have he := h p
  rw [← multiplicities_count] at he
  omega

/-- Direct closure K1 on arbitrary lists of cube profiles with even multiplicities. -/
theorem even_multiplicities_centre (xs : Cube) (h : ∀ p, multiplicities xs p % 2=0) (v : Score) :
    fibre xs v ≤ fibre xs 0 := by
  have hp := (all_even_permutation xs h).map cubeScore
  unfold fibre
  rw [signed_perm hp v,signed_perm hp 0,List.map_append]
  exact signed_doubled_centre _ v

#print axioms multiplicities_count
#print axioms all_even_permutation
#print axioms even_multiplicities_centre
end
end CF028
















namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section
local instance : DecidableEq Score := Classical.decEq _
local instance : DecidableEq Counts := Classical.decEq _

/-- The sum of the unsigned labelled scores in one part of a partition. -/
def totalScore (xs : List Score) : Score := xs.foldr (·+·) 0

theorem totalScore_append (xs ys : List Score) :
    totalScore (xs++ys) = totalScore xs + totalScore ys := by
  induction xs with
  | nil => simp [totalScore]
  | cons a xs ih =>
    change a+totalScore (xs++ys) = (a+totalScore xs)+totalScore ys
    rw [ih,add_assoc]

theorem totalScore_perm {xs ys : List Score} (h : xs.Perm ys) : totalScore xs = totalScore ys := by
  induction h with
  | nil => rfl
  | cons a h ih => exact congrArg (fun t => a+t) ih
  | swap a b xs => simp only [totalScore,List.foldr_cons]; ac_rfl
  | trans p q hp hq => exact hp.trans hq

theorem partition_perm (xs : List Score) (p : List Score × List Score)
    (hp : p ∈ partitions xs) : (p.1++p.2).Perm xs := by
  induction xs generalizing p with
  | nil =>
    have he : p=([],[]) := by simpa [partitions] using hp
    subst p
    exact List.Perm.refl _
  | cons a xs ih =>
    simp only [partitions,List.mem_append,List.mem_map] at hp
    rcases hp with ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩
    · exact (ih q hq).cons a
    · exact (List.perm_middle).trans ((ih q hq).cons a)

theorem concatenated_partition (xs ys : List Score) : (xs,ys) ∈ partitions (xs++ys) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => simp [partitions]
    | cons a ys ih =>
      exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨([],ys),ih,rfl⟩))
  | cons a xs ih =>
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨(xs,ys),ih,rfl⟩))

theorem signed_partitions_score (xs : List Score) (v : Score) :
    signed xs v = sumN (partitions xs) (fun p => if totalScore p.1-totalScore p.2=v then 1 else 0) := by
  induction xs generalizing v with
  | nil => simp [signed,partitions,sumN,totalScore,eq_comm]
  | cons a xs ih =>
    rw [signed,partition_sum_cons,ih,ih]
    have h1 (p : List Score × List Score) :
        totalScore (a::p.1)-totalScore p.2=v ↔ totalScore p.1-totalScore p.2=v-a := by
      constructor <;> intro h <;> ext i <;> have he := congrFun h i <;>
        simp only [totalScore,List.foldr_cons,Pi.add_apply,Pi.sub_apply] at he ⊢ <;> omega
    have h2 (p : List Score × List Score) :
        totalScore p.1-totalScore (a::p.2)=v ↔ totalScore p.1-totalScore p.2=v+a := by
      constructor <;> intro h <;> ext i <;> have he := congrFun h i <;>
        simp only [totalScore,List.foldr_cons,Pi.add_apply,Pi.sub_apply] at he ⊢ <;> omega
    simp only [h1,h2]

theorem centre_partitions_score (xs : List Score) :
    signed xs 0 = sumN (partitions xs) (fun p => if totalScore p.1=totalScore p.2 then 1 else 0) := by
  simp only [signed_partitions_score,sub_eq_zero]

private theorem equal_sum_term {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ a ∈ xs, f a ≤ g a) (he : sumN xs f = sumN xs g) (a : α) (ha : a ∈ xs) : f a=g a := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    have hb := h b (List.mem_cons_self ..)
    have ht (x : α) (hx : x ∈ xs) : f x ≤ g x := h x (List.mem_cons_of_mem _ hx)
    have hs := sumN_mono xs f g ht
    change f b+sumN xs f = g b+sumN xs g at he
    rcases List.mem_cons.mp ha with rfl | ha
    · omega
    · exact ih ht (by omega) ha

private theorem multiplicity_double_marks (wanted : List Score) (hn : wanted.Nodup) :
    markCount (wanted++wanted) wanted = 2^wanted.length := by
  rw [markCount_product _ _ hn]
  have he (v : Score) (hv : v∈wanted) : listMultiplicity (wanted++wanted) v=2 := by
    have h1 : listMultiplicity wanted v=1 := by
      unfold listMultiplicity
      rw [singleWeight wanted v 1 hn,if_pos hv]
    unfold listMultiplicity at *
    rw [sumN_append,h1]
  have hmap (ys : List Score) (hys : ∀ v ∈ ys, v∈wanted) :
      (ys.map (listMultiplicity (wanted++wanted))).prod = 2^ys.length := by
    induction ys with
    | nil => rfl
    | cons v ys ih =>
      have ht (x : Score) (hx : x∈ys) := hys x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons,List.prod_cons,List.length_cons,he v (hys v (by simp)),ih ht,pow_succ]
      ac_rfl
  exact hmap wanted (fun _ h => h)

/-- For a doubled distinct marker list whose centre count is 2^k, the balanced
partitions are precisely the choices marking one copy of each wanted profile. -/
theorem balanced_iff_marked (wanted residue : List Score) (hn : wanted.Nodup)
    (hperm : residue.Perm (wanted++wanted)) (hc : signed (wanted++wanted) 0=2^wanted.length)
    (p : List Score × List Score) (hp : p∈partitions residue) :
    totalScore p.1=totalScore p.2 ↔ p.2.Perm wanted := by
  classical
  let f : List Score × List Score → Nat := fun q => if q.2.Perm wanted then 1 else 0
  let g : List Score × List Score → Nat := fun q => if totalScore q.1=totalScore q.2 then 1 else 0
  have hw (q : List Score × List Score) (hq : q∈partitions residue) : f q≤g q := by
    by_cases h : q.2.Perm wanted
    · have hright := totalScore_perm h
      have ht := totalScore_perm ((partition_perm residue q hq).trans hperm)
      rw [totalScore_append,totalScore_append] at ht
      have he : totalScore q.1=totalScore q.2 := by
        ext i
        have hu := congrFun ht i
        have hr := congrFun hright i
        simp only [Pi.add_apply] at hu
        omega
      simp [f,g,h,he]
    · simp [f,h]
  have hmass : sumN (partitions residue) f = 2^wanted.length := by
    change markCount residue wanted=2^wanted.length
    have he (v : Score) : listMultiplicity residue v = listMultiplicity (wanted++wanted) v :=
      sumN_perm hperm (fun u => if u=v then 1 else 0)
    calc
      markCount residue wanted = markProduct residue wanted := markCount_product _ _ hn
      _ = markProduct (wanted++wanted) wanted := by unfold markProduct; rw [funext he]
      _ = markCount (wanted++wanted) wanted := (markCount_product _ _ hn).symm
      _ = _ := multiplicity_double_marks wanted hn
  have hcentral : sumN (partitions residue) g = 2^wanted.length := by
    rw [← centre_partitions_score, signed_perm hperm 0, hc]
  have hpoint := equal_sum_term _ f g hw (hmass.trans hcentral.symm) p hp
  by_cases ha : totalScore p.1=totalScore p.2 <;> by_cases hb : p.2.Perm wanted <;> simp [ha,hb,f,g] at hpoint ⊢

#print axioms signed_partitions_score
#print axioms balanced_iff_marked
private theorem sumN_mul_const_right {α : Type} (xs : List α) (f : α → Nat) (k : Nat) :
    sumN xs (fun x => f x*k) = sumN xs f*k := by
  induction xs with
  | nil => simp [sumN]
  | cons a xs ih =>
    change f a*k + sumN xs (fun x => f x*k) = (f a+sumN xs f)*k
    rw [ih,Nat.add_mul]

private theorem sumN_mul_const_left {α : Type} (xs : List α) (f : α → Nat) (k : Nat) :
    sumN xs (fun x => k*f x) = k*sumN xs f := by
  have he : (fun x => k*f x) = (fun x => f x*k) := by funext x; exact Nat.mul_comm _ _
  rw [he,sumN_mul_const_right,Nat.mul_comm]

private theorem sumN_products {α β : Type} (xs : List α) (ys : List β) (f : α→Nat) (g : β→Nat) :
    sumN xs (fun a => sumN ys (fun b => f a*g b)) = sumN xs f * sumN ys g := by
  simp only [sumN_mul_const_left,sumN_mul_const_right]

private def centralTag (u v : List Score) : Nat := if totalScore u=totalScore v then 1 else 0
private noncomputable def shapeTag (r wanted : List Score) : Nat := by
  classical
  exact if r.Perm wanted then 1 else 0

private theorem shapeTag_perm (xs ys wanted : List Score) (h : xs.Perm ys) :
    shapeTag xs wanted = shapeTag ys wanted := by
  classical
  have he : xs.Perm wanted ↔ ys.Perm wanted := ⟨fun h1 => h.symm.trans h1, fun h1 => h.trans h1⟩
  simp only [shapeTag,he]

/-- Weighted mass of every labelled removal of the prescribed doubled profile list. -/
def fixedResidueMass (xs wanted : List Score) : Nat :=
  sumN (partitions xs) (fun p => signed p.1 0 * signed p.2 0 * shapeTag p.2 (wanted++wanted))

/-- The same mass written as a product of marked counts on each central selection. -/
def fixedCentralMarks (xs wanted : List Score) : Nat :=
  sumN (partitions xs) (fun p => centralTag p.1 p.2 * (markCount p.1 wanted * markCount p.2 wanted))

/-- Exact global exchange, for a prescribed set whose doubled list has 2^k central assignments. -/
theorem fixed_residue_balanced_marking (xs wanted : List Score) (hn : wanted.Nodup)
    (hc : signed (wanted++wanted) 0=2^wanted.length) :
    fixedResidueMass xs wanted = fixedCentralMarks xs wanted := by
  classical
  let G := fun a b c d => centralTag a b*centralTag c d*shapeTag (c++d) (wanted++wanted)
  have he := marked_choices_double_count xs G
  have left (p : List Score × List Score) :
      sumN (partitions p.1) (fun k => sumN (partitions p.2) (fun r => G k.1 k.2 r.1 r.2)) =
        signed p.1 0*signed p.2 0*shapeTag p.2 (wanted++wanted) := by
    have he' : sumN (partitions p.1) (fun k => sumN (partitions p.2) (fun r => G k.1 k.2 r.1 r.2)) =
        sumN (partitions p.1) (fun k => sumN (partitions p.2) (fun r =>
          centralTag k.1 k.2*(centralTag r.1 r.2*shapeTag p.2 (wanted++wanted)))) := by
      apply Nat.le_antisymm <;> apply sumN_mono <;> intro k hk <;> apply sumN_mono <;> intro r hr <;>
        simp only [G, shapeTag_perm _ _ _ (partition_perm p.2 r hr),Nat.mul_assoc,Nat.le_refl]
    rw [he',sumN_products,sumN_mul_const_right,centre_partitions_score,centre_partitions_score,Nat.mul_assoc]
    rfl
  have right (p : List Score × List Score) :
      sumN (partitions p.1) (fun k => sumN (partitions p.2) (fun r => G k.1 r.1 k.2 r.2)) =
        centralTag p.1 p.2*(markCount p.1 wanted*markCount p.2 wanted) := by
    have he' : sumN (partitions p.1) (fun k => sumN (partitions p.2) (fun r => G k.1 r.1 k.2 r.2)) =
        sumN (partitions p.1) (fun k => sumN (partitions p.2) (fun r =>
          (centralTag p.1 p.2*shapeTag k.2 wanted)*shapeTag r.2 wanted)) := by
      have point (k r : List Score × List Score) (hk : k∈partitions p.1) (hr : r∈partitions p.2) :
          G k.1 r.1 k.2 r.2 = (centralTag p.1 p.2*shapeTag k.2 wanted)*shapeTag r.2 wanted := by
        have hs := totalScore_perm (partition_perm p.1 k hk)
        have ht := totalScore_perm (partition_perm p.2 r hr)
        rw [totalScore_append] at hs ht
        have hcenter (hbal : totalScore k.2=totalScore r.2) :
            totalScore k.1=totalScore r.1 ↔ totalScore p.1=totalScore p.2 := by
          rw [← hs,← ht,hbal]
          constructor
          · intro he; rw [he]
          · intro he; ext i; have hh := congrFun he i; simp only [Pi.add_apply] at hh; omega
        by_cases hshape : (k.2++r.2).Perm (wanted++wanted)
        · have hb := balanced_iff_marked wanted (k.2++r.2) hn hshape hc (k.2,r.2) (concatenated_partition _ _)
          change totalScore k.2=totalScore r.2 ↔ r.2.Perm wanted at hb
          by_cases hbal : totalScore k.2=totalScore r.2
          · have hr' := hb.mp hbal
            have hl : k.2.Perm wanted := by
              have h := (hr'.append_left k.2).symm.trans hshape
              exact (List.perm_append_right_iff wanted).mp h
            simp only [G,centralTag,shapeTag,if_pos hbal,if_pos hshape,if_pos hl,if_pos hr',hcenter hbal,
              Nat.mul_one]
          · simp only [G,centralTag,shapeTag,if_neg hbal,if_neg (mt hb.mpr hbal),Nat.mul_zero,zero_mul]
        · have hnot : ¬(k.2.Perm wanted ∧ r.2.Perm wanted) := fun h => hshape (h.1.append h.2)
          by_cases hl : k.2.Perm wanted
          · have hr' : ¬r.2.Perm wanted := fun h => hnot ⟨hl,h⟩
            simp only [G,shapeTag,if_neg hshape,if_neg hr',Nat.mul_zero]
          · simp only [G,shapeTag,if_neg hshape,if_neg hl,Nat.mul_zero,zero_mul]
      apply Nat.le_antisymm <;> apply sumN_mono <;> intro k hk <;> apply sumN_mono <;> intro r hr <;>
        rw [point k r hk hr]
    rw [he',sumN_products,sumN_mul_const_left,Nat.mul_assoc]
    rfl
  unfold fixedResidueMass fixedCentralMarks
  simp only [left,right] at he
  exact he

theorem fixed_residue_product (xs wanted : List Score) (hn : wanted.Nodup)
    (hc : signed (wanted++wanted) 0=2^wanted.length) :
    fixedResidueMass xs wanted = sumN (partitions xs) (fun p => centralTag p.1 p.2 *
      (wanted.map (fun v => listMultiplicity p.1 v*listMultiplicity p.2 v)).prod) := by
  rw [fixed_residue_balanced_marking xs wanted hn hc]
  simp only [fixedCentralMarks,balanced_marks_product _ _ _ hn]

#print axioms fixed_residue_balanced_marking
#print axioms fixed_residue_product
/-- A fixed support can be read in the mixed proper sum if it has a marker
missing from each of the two sides, and the total size is strictly larger. -/
theorem fixed_residue_is_mixed (xs ys wanted : List Score)
    (hx : ∃ t∈wanted, t∉xs) (hy : ∃ t∈wanted, t∉ys)
    (hlen : 2*wanted.length < xs.length+ys.length) :
    fixedResidueMass (xs++ys) wanted =
      mixedSum xs ys (fun a r => signed a 0*signed r 0*shapeTag r (wanted++wanted)) := by
  classical
  let g : (List Score × List Score) → (List Score × List Score) → Nat := fun p q =>
    signed (p.1++q.1) 0*signed (p.2++q.2) 0*shapeTag (p.2++q.2) (wanted++wanted)
  unfold fixedResidueMass
  rw [partitions_append_sum]
  change sumN (partitions xs) (fun p => sumN (partitions ys) (g p)) = _
  unfold mixedSum withRight
  have hvanish (p q : List Score × List Score) (hp : p∈partitions xs) (hq : q∈partitions ys)
      (ha : p.2=[] ∨ q.2=[] ∨ (p.1=[] ∧ q.1=[])) : g p q=0 := by
    have ⟨hl, hm⟩ := part_size_and_support xs p hp
    have ⟨hr, hn⟩ := part_size_and_support ys q hq
    have hfalse : ¬ (p.2++q.2).Perm (wanted++wanted) := by
      intro hperm
      rcases ha with ha | ha | ⟨hpa,hqa⟩
      · obtain ⟨t,ht,hex⟩ := hy
        have hu := hperm.symm.subset (List.mem_append.mpr (Or.inl ht))
        exact hex (hn t (List.mem_append.mpr (Or.inr (by simpa [ha] using hu))))
      · obtain ⟨t,ht,hex⟩ := hx
        have hu := hperm.symm.subset (List.mem_append.mpr (Or.inl ht))
        exact hex (hm t (List.mem_append.mpr (Or.inr (by simpa [ha] using hu))))
      · have he := hperm.length_eq
        simp only [List.length_append] at he
        simp only [hpa,hqa,List.length_nil,zero_add] at hl hr
        omega
    simp [g,shapeTag,hfalse]
  have he (p : List Score × List Score) (hp : p∈partitions xs) :
      sumN (partitions ys) (g p) = if p.2=[] then 0 else sumN (partitions ys) (fun q =>
        if q.2=[] then 0 else if p.1=[] ∧ q.1=[] then 0 else g p q) := by
    by_cases h : p.2=[]
    · rw [if_pos h]
      have hh : sumN (partitions ys) (g p) ≤ sumN (partitions ys) (fun _ => 0) := by
        apply sumN_mono
        intro q hq
        rw [hvanish p q hp hq (Or.inl h)]
      rw [sumN_zero] at hh
      omega
    · rw [if_neg h]
      apply Nat.le_antisymm <;> apply sumN_mono <;> intro q hq
      all_goals
        by_cases hq' : q.2=[]
        · simp only [if_pos hq',hvanish p q hp hq (Or.inr (Or.inl hq')),Nat.le_refl]
        · by_cases hl : p.1=[] ∧ q.1=[]
          · simp only [if_neg hq',if_pos hl,hvanish p q hp hq (Or.inr (Or.inr hl)),Nat.le_refl]
          · simp only [if_neg hq',if_neg hl,Nat.le_refl]
  apply Nat.le_antisymm <;> apply sumN_mono <;> intro p hp <;> rw [he p hp]

/-- A fixed mixed weighted residue equals its per-central-selection product. -/
theorem fixed_mixed_residue_product (xs ys wanted : List Score)
    (hx : ∃ t∈wanted, t∉xs) (hy : ∃ t∈wanted, t∉ys) (hlen : 2*wanted.length < xs.length+ys.length)
    (hn : wanted.Nodup) (hc : signed (wanted++wanted) 0=2^wanted.length) :
    mixedSum xs ys (fun a r => signed a 0*signed r 0*shapeTag r (wanted++wanted)) =
      sumN (partitions (xs++ys)) (fun p => centralTag p.1 p.2 *
        (wanted.map (fun v => listMultiplicity p.1 v*listMultiplicity p.2 v)).prod) := by
  rw [← fixed_residue_is_mixed xs ys wanted hx hy hlen,fixed_residue_product _ _ hn hc]

#print axioms fixed_residue_is_mixed
#print axioms fixed_mixed_residue_product
/-- The score representation distinguishes all eight cube profiles. -/
theorem cubeScore_injective : Function.Injective cubeScore := by
  have h : ∀ p q : Fin 8, scoreKey (cubeScore p)=scoreKey (cubeScore q) → p=q := by decide
  intro p q hp
  exact h p q (congrArg scoreKey hp)

def pairWanted (p q : Fin 8) : List Score := [cubeScore p,cubeScore q]
def tripleWanted (p q r : Fin 8) : List Score := [cubeScore p,cubeScore q,cubeScore r]

private theorem pairWanted_shape (p q : Fin 8) :
    (pairWanted p q++pairWanted p q).Perm ((pairResidue p q).map cubeScore) := by
  exact (List.Perm.swap (cubeScore p) (cubeScore q) [cubeScore q]).cons (cubeScore p)

private theorem tripleWanted_shape (p q r : Fin 8) :
    (tripleWanted p q r++tripleWanted p q r).Perm ((tripleResidue p q r).map cubeScore) := by
  let a := cubeScore p
  let b := cubeScore q
  let c := cubeScore r
  change [a,b,c,a,b,c].Perm [a,a,b,b,c,c]
  have h1 : [b,c,a,b,c].Perm [a,b,c,b,c] := List.perm_middle (l₁ := [b,c]) (l₂ := [b,c])
  have h2 : [b,c,b,c].Perm [b,b,c,c] := (List.Perm.swap b c [c]).cons b
  exact (h1.trans ((h2.cons a))).cons a

private theorem pairWanted_centre (p q : Fin 8) (h : p.val<q.val) :
    signed (pairWanted p q++pairWanted p q) 0=2^(pairWanted p q).length := by
  rw [signed_perm (pairWanted_shape p q) 0]
  exact (checkSmallResidue_sound _ _ _ (pair_residue_table p q h)).1

private theorem tripleWanted_centre (p q r : Fin 8) (hp : p.val<q.val) (hq : q.val<r.val) :
    signed (tripleWanted p q r++tripleWanted p q r) 0=2^(tripleWanted p q r).length := by
  rw [signed_perm (tripleWanted_shape p q r) 0]
  exact (checkSmallResidue_sound _ _ _ (triple_residue_table p q r hp hq)).1

theorem pairWanted_nodup (p q : Fin 8) (hp : p.val<q.val) : (pairWanted p q).Nodup := by
  have h : cubeScore p≠cubeScore q := fun he => (Nat.ne_of_lt hp) (congrArg Fin.val (cubeScore_injective he))
  simp [pairWanted,h]

theorem tripleWanted_nodup (p q r : Fin 8) (hp : p.val<q.val) (hq : q.val<r.val) : (tripleWanted p q r).Nodup := by
  have h1 : cubeScore p≠cubeScore q := fun he => (Nat.ne_of_lt hp) (congrArg Fin.val (cubeScore_injective he))
  have h2 : cubeScore p≠cubeScore r := fun he => (Nat.ne_of_lt (lt_trans hp hq)) (congrArg Fin.val (cubeScore_injective he))
  have h3 : cubeScore q≠cubeScore r := fun he => (Nat.ne_of_lt hq) (congrArg Fin.val (cubeScore_injective he))
  simp [tripleWanted,h1,h2,h3]

/-- Either marked credits' allowed profile families. -/
def allowedWanted (wanted : List Score) : Prop :=
    (∃ p q : Fin 8, p.val<q.val ∧ wanted=pairWanted p q) ∨
    (∃ p q r : Fin 8, p.val<q.val ∧ q.val<r.val ∧ wanted=tripleWanted p q r)

private theorem allowedWanted_centred (wanted : List Score) (h : allowedWanted wanted) :
    wanted.Nodup ∧ signed (wanted++wanted) 0 = 2^wanted.length := by
  rcases h with ⟨p,q,hp,rfl⟩ | ⟨p,q,r,hp,hq,rfl⟩
  · exact ⟨pairWanted_nodup p q hp,pairWanted_centre p q hp⟩
  · exact ⟨tripleWanted_nodup p q r hp hq,tripleWanted_centre p q r hp hq⟩

private theorem doubled_shape_cancel {a b : List Score} (h : (a++a).Perm (b++b)) : a.Perm b := by
  apply List.perm_iff_count.mpr
  intro t
  have he := h.count_eq t
  simp only [List.count_append] at he
  omega

private theorem sum_congr_mem {α : Type} (xs : List α) (f g : α→Nat)
    (h : ∀ x∈xs, f x=g x) : sumN xs f = sumN xs g := by
  exact Nat.le_antisymm (sumN_mono _ _ _ (fun x hx => Nat.le_of_eq (h x hx)))
    (sumN_mono _ _ _ (fun x hx => Nat.le_of_eq (h x hx).symm))

private theorem sum_tag_at_most_one (family : List (List Score))
    (hf : family.Pairwise (fun a b => ¬a.Perm b)) (r : List Score) :
    sumN family (fun wanted => shapeTag r (wanted++wanted)) ≤ 1 := by
  classical
  induction family with
  | nil => exact Nat.zero_le _
  | cons a rest ih =>
    obtain ⟨hrest,hp⟩ := List.pairwise_cons.mp hf
    change shapeTag r (a++a)+sumN rest (fun wanted => shapeTag r (wanted++wanted)) ≤ 1
    by_cases h : r.Perm (a++a)
    · have hskip (b : List Score) (hb : b∈rest) : shapeTag r (b++b)=0 := by
        have he : ¬r.Perm (b++b) := fun h' => hrest b hb (doubled_shape_cancel (h.symm.trans h'))
        simp [shapeTag,he]
      rw [sum_congr_mem rest _ (fun _=>0) hskip,sumN_zero]
      simp [shapeTag,h]
    · simpa [shapeTag,h] using ih hp

private theorem family_mixed_swap (xs ys : List Score) (family : List (List Score))
    (f : List Score → List Score → List Score → Nat) :
    sumN family (fun wanted => mixedSum xs ys (f wanted)) =
      mixedSum xs ys (fun a r => sumN family (fun wanted => f wanted a r)) := by
  induction family with
  | nil =>
    change 0 = mixedSum xs ys (fun _ _ => 0)
    simpa using (mixedSum_scale xs ys (fun _ _ => 1) 0).symm
  | cons a tail ih =>
    change mixedSum xs ys (f a) + sumN tail (fun wanted => mixedSum xs ys (f wanted)) =
      mixedSum xs ys (fun l r => f a l r + sumN tail (fun wanted => f wanted l r))
    rw [ih,mixedSum_add]

private theorem tag_credit_bound (family : List (List Score))
    (hf : family.Pairwise (fun a b => ¬a.Perm b)) (ha : ∀ w∈family, allowedWanted w)
    (a r : List Score) :
    3*sumN family (fun w => signed a 0*signed r 0*shapeTag r (w++w)) ≤ pairCredit a r+tripleCredit a r := by
  classical
  rw [sumN_mul_const_left]
  by_cases h2 : isPairResidue r
  · have h3 := residue_credits_disjoint r h2
    rw [pairCredit,tripleCredit,if_pos h2,if_neg h3,Nat.add_zero]
    have hb := Nat.mul_le_mul_left (signed a 0*signed r 0) (sum_tag_at_most_one family hf r)
    rw [Nat.mul_one] at hb
    exact Nat.mul_le_mul_left 3 hb
  · by_cases h3 : isTripleResidue r
    · rw [pairCredit,tripleCredit,if_neg h2,if_pos h3,Nat.zero_add]
      have hb := Nat.mul_le_mul_left (signed a 0*signed r 0) (sum_tag_at_most_one family hf r)
      rw [Nat.mul_one] at hb
      exact Nat.mul_le_mul_left 3 hb
    · have hz (w : List Score) (hw : w∈family) : shapeTag r (w++w)=0 := by
        have he : ¬ r.Perm (w++w) := by
          intro hp
          rcases ha w hw with ⟨p,q,h,rfl⟩ | ⟨p,q,s,hp',hq,rfl⟩
          · exact h2 ⟨p,q,h,hp.trans (pairWanted_shape p q)⟩
          · exact h3 ⟨p,q,s,hp',hq,hp.trans (tripleWanted_shape p q s)⟩
        simp [shapeTag,he]
      rw [sum_congr_mem family _ (fun _=>0) hz,sumN_zero]
      simp [pairCredit,tripleCredit,h2,h3]

/-- A non-overlapping family of mixed marker lists gives a certified global
lower bound on the actual budget through the per-central-selection products. -/
theorem mixed_credit_from_marker_family (xs ys : List Score) (family : List (List Score))
    (hf : family.Pairwise (fun a b => ¬a.Perm b))
    (ha : ∀ w∈family, allowedWanted w)
    (hm : ∀ w∈family, (∃ t∈w, t∉xs) ∧ (∃ t∈w, t∉ys) ∧ 2*w.length<xs.length+ys.length) :
    3*sumN family (fun wanted => sumN (partitions (xs++ys)) (fun p => centralTag p.1 p.2 *
      (wanted.map (fun v => listMultiplicity p.1 v*listMultiplicity p.2 v)).prod)) ≤
        mixedSum xs ys pairCredit+mixedSum xs ys tripleCredit := by
  have h : sumN family (fun wanted => sumN (partitions (xs++ys)) (fun p => centralTag p.1 p.2 *
      (wanted.map (fun v => listMultiplicity p.1 v*listMultiplicity p.2 v)).prod)) =
      sumN family (fun w => mixedSum xs ys (fun a r => signed a 0*signed r 0*shapeTag r (w++w))) := by
    apply sum_congr_mem
    intro w hw
    obtain ⟨hx,hy,hlen⟩ := hm w hw
    obtain ⟨hn,hc⟩ := allowedWanted_centred w (ha w hw)
    exact (fixed_mixed_residue_product xs ys w hx hy hlen hn hc).symm
  rw [h,family_mixed_swap, ← mixedSum_scale, ← mixedSum_add]
  apply mixedSum_mono
  intro p hp q hq hpn hqn hpq
  exact tag_credit_bound family hf ha (p.1++q.1) (p.2++q.2)

#print axioms cubeScore_injective
#print axioms mixed_credit_from_marker_family
/-- The labelled bipartition enumerator on actual cube profiles. -/
def cubePartitions : Cube → List (Cube × Cube)
  | [] => [([],[])]
  | a::xs => (cubePartitions xs).map (fun p => (a::p.1,p.2)) ++
      (cubePartitions xs).map (fun p => (p.1,a::p.2))

theorem cubePartitions_scores (xs : Cube) :
    (cubePartitions xs).map (fun p => (p.1.map cubeScore,p.2.map cubeScore)) =
      partitions (xs.map cubeScore) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [cubePartitions,partitions,List.map_append,List.map_map,List.map_cons,← ih,Function.comp_def]

def partitionDeviation (p : Cube × Cube) : Counts := multiplicities p.1-multiplicities p.2

theorem cubePartitions_occupations (xs : Cube) :
    (cubePartitions xs).map partitionDeviation = choiceDeviations xs := by
  induction xs with
  | nil => simp [cubePartitions,partitionDeviation,choiceDeviations,multiplicities]
  | cons a xs ih =>
    simp only [cubePartitions,choiceDeviations,List.map_append,List.map_map,← ih,Function.comp_def]
    have he (p : Cube × Cube) : partitionDeviation (a::p.1,p.2)=partitionDeviation p+unitProfile a := by
      ext i
      simp only [partitionDeviation,multiplicities,Pi.add_apply,Pi.sub_apply]
      omega
    have hf (p : Cube × Cube) : partitionDeviation (p.1,a::p.2)=partitionDeviation p-unitProfile a := by
      ext i
      simp only [partitionDeviation,multiplicities,Pi.add_apply,Pi.sub_apply]
      omega
    simp only [he,hf]

theorem cubePartitions_count_split (xs : Cube) (p : Cube × Cube) (hp : p∈cubePartitions xs) :
    multiplicities p.1+multiplicities p.2=multiplicities xs := by
  induction xs generalizing p with
  | nil =>
    have h : p=([],[]) := by simpa [cubePartitions] using hp
    subst p
    simp [multiplicities]
  | cons a xs ih =>
    simp only [cubePartitions,List.mem_append,List.mem_map] at hp
    rcases hp with ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩
    · have h := ih q hq
      simp only [multiplicities]
      rw [add_right_comm,h]
    · have h := ih q hq
      simp only [multiplicities]
      rw [← add_assoc,h]

theorem scoreSum_multiplicities (xs : Cube) : totalScore (xs.map cubeScore) = moment (multiplicities xs) := by
  induction xs with
  | nil => simp [totalScore,multiplicities,moment_zero]
  | cons a xs ih =>
    change cubeScore a+totalScore (xs.map cubeScore) = moment (multiplicities xs+unitProfile a)
    rw [ih,moment_add]
    unfold cubeScore
    ac_rfl

theorem profile_label_multiplicity (xs : Cube) (p : Fin 8) :
    listMultiplicity (xs.map cubeScore) (cubeScore p) = (multiplicities xs p).toNat := by
  unfold listMultiplicity
  rw [sumN_map]
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    rw [count_cons_nat]
    change (if cubeScore q=cubeScore p then 1 else 0)+sumN xs _ = _
    rw [ih]
    have he : cubeScore q=cubeScore p ↔ q=p := ⟨fun h => cubeScore_injective h,congrArg cubeScore⟩
    by_cases h : q=p
    · subst q; simp only [if_true,Nat.add_comm]
    · simp [he,h,Ne.symm h]

/-- For an actual labelled partition, the positive multiplicity is the selected occupation. -/
theorem split_selectedAt (xs : Cube) (p : Cube × Cube) (hp : p∈cubePartitions xs) (i : Fin 8) :
    selectedAt xs (partitionDeviation p) i = (multiplicities p.1 i).toNat := by
  have h := congrFun (cubePartitions_count_split xs p hp) i
  unfold selectedAt partitionDeviation
  change ((multiplicities xs i+(multiplicities p.1 i-multiplicities p.2 i))/2).toNat = _
  change multiplicities p.1 i+multiplicities p.2 i=multiplicities xs i at h
  omega

theorem split_unselectedAt (xs : Cube) (p : Cube × Cube) (hp : p∈cubePartitions xs) (i : Fin 8) :
    (multiplicities xs i).toNat-selectedAt xs (partitionDeviation p) i = (multiplicities p.2 i).toNat := by
  rw [split_selectedAt xs p hp i]
  have h := congrFun (cubePartitions_count_split xs p hp) i
  change multiplicities p.1 i+multiplicities p.2 i=multiplicities xs i at h
  have hA := multiplicities_nonneg p.1 i
  have hB := multiplicities_nonneg p.2 i
  omega

/-- The product of marked selections within an occupation, before applying binomial multiplicity. -/
def occupationMarks (xs wanted : Cube) (d : Counts) : Nat :=
  (wanted.map (fun p => selectedAt xs d p*((multiplicities xs p).toNat-selectedAt xs d p))).prod

/-- The profile-multiplicity version of the marked count. Each distinct central
occupation appears exactly once, with its binomial weight. -/
theorem fixed_marks_occupation_formula (xs wanted : Cube)
    (hn : (wanted.map cubeScore).Nodup) :
    fixedCentralMarks (xs.map cubeScore) (wanted.map cubeScore) =
      sumN (uniqueSupport (choiceDeviations xs)) (fun d => if moment d=0 then
        product8 (fun p => choosePascal (multiplicities xs p).toNat (selectedAt xs d p)) * occupationMarks xs wanted d else 0) := by
  unfold fixedCentralMarks
  rw [← cubePartitions_scores,sumN_map]
  let W : Counts → Nat := fun d => if moment d=0 then occupationMarks xs wanted d else 0
  have he : sumN (cubePartitions xs) (fun x => centralTag (x.1.map cubeScore) (x.2.map cubeScore) *
        (markCount (x.1.map cubeScore) (wanted.map cubeScore)*markCount (x.2.map cubeScore) (wanted.map cubeScore))) =
      sumN (cubePartitions xs) (fun p => W (partitionDeviation p)) := by
    apply sum_congr_mem
    intro p hp
    rw [balanced_marks_product _ _ _ hn,List.map_map]
    have ha (i : Fin 8) : listMultiplicity (p.1.map cubeScore) (cubeScore i)=selectedAt xs (partitionDeviation p) i := by
      rw [profile_label_multiplicity,split_selectedAt xs p hp]
    have hb (i : Fin 8) : listMultiplicity (p.2.map cubeScore) (cubeScore i)=
        (multiplicities xs i).toNat-selectedAt xs (partitionDeviation p) i := by
      rw [profile_label_multiplicity,split_unselectedAt xs p hp]
    have hw : (List.map ((fun p' => listMultiplicity (p.1.map cubeScore) p' *
        listMultiplicity (p.2.map cubeScore) p') ∘ cubeScore) wanted).prod = occupationMarks xs wanted (partitionDeviation p) := by
      simp only [Function.comp_def,ha,hb,occupationMarks]
    rw [hw]
    simp only [centralTag,W,scoreSum_multiplicities,partitionDeviation,moment_sub,sub_eq_zero]
    split <;> simp
  rw [he,← sumN_map,cubePartitions_occupations,sumN_by_uniqueSupport]
  apply sum_congr_mem
  intro d hd
  have hh := occupationCount_binomial xs d ((labelled_occupation_admissible xs d).mp ((mem_uniqueSupport _ _).mp hd))
  change listMultiplicity (choiceDeviations xs) d = _ at hh
  rw [hh]
  by_cases h : moment d=0 <;> simp [W,h]

#print axioms cubePartitions_occupations
#print axioms fixed_marks_occupation_formula
/-- The binomial-weighted sum of a fixed profile product over central occupations. -/
def occupationCredit (xs wanted : Cube) : Nat :=
  sumN (uniqueSupport (choiceDeviations xs)) (fun d => if moment d=0 then
    product8 (fun p => choosePascal (multiplicities xs p).toNat (selectedAt xs d p)) * occupationMarks xs wanted d else 0)

/-- Global K44 credit in occupation coordinates, for a disjoint list of mixed supports. -/
theorem occupied_marker_family_credit (a b : Cube) (family : List Cube)
    (hf : (family.map (fun w => w.map cubeScore)).Pairwise (fun a b => ¬a.Perm b))
    (ha : ∀ w∈family, allowedWanted (w.map cubeScore))
    (hm : ∀ w∈family, (∃ t∈w.map cubeScore, t∉a.map cubeScore) ∧
      (∃ t∈w.map cubeScore, t∉b.map cubeScore) ∧ 2*w.length<a.length+b.length) :
    3*sumN family (occupationCredit (a++b)) ≤
      mixedSum (a.map cubeScore) (b.map cubeScore) pairCredit +
      mixedSum (a.map cubeScore) (b.map cubeScore) tripleCredit := by
  have h := mixed_credit_from_marker_family (a.map cubeScore) (b.map cubeScore)
      (family.map (fun w => w.map cubeScore)) hf
      (fun w hw => by obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hw; exact ha t ht)
      (fun w hw => by
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hw
        simpa only [List.length_map] using hm t ht)
  rw [sumN_map] at h
  have he : sumN family (fun w => sumN (partitions (a.map cubeScore++b.map cubeScore))
      (fun p => centralTag p.1 p.2 *
        ((w.map cubeScore).map (fun v => listMultiplicity p.1 v*listMultiplicity p.2 v)).prod)) =
      sumN family (occupationCredit (a++b)) := by
    apply sum_congr_mem
    intro w hw
    have hn := (allowedWanted_centred _ (ha w hw)).1
    have he := fixed_marks_occupation_formula (a++b) w hn
    unfold fixedCentralMarks at he
    rw [List.map_append] at he
    simp only [← balanced_marks_product _ _ _ hn]
    exact he
  rwa [he] at h

/-- For full support, the remaining sufficient hypothesis is now expressed entirely
in binomial-weighted central occupations, with disjoint concrete profile markers. -/
theorem full_odd_from_occupation_credit (a b : Cube) (family : List Cube)
    (ha : a ≠ []) (hb : b ≠ [])
    (haSide : oneSide 105 (a.map cubeScore)) (hbSide : oneSide 150 (b.map cubeScore))
    (haOut : ∀ p : Fin 8, bit 105 p.val=0 → multiplicities a p=0)
    (hbOut : ∀ p : Fin 8, bit 150 p.val=0 → multiplicities b p=0)
    (haFull : ∀ p : Fin 8, bit 105 p.val=1 → 0 < multiplicities a p)
    (hbFull : ∀ p : Fin 8, bit 150 p.val=1 → 0 < multiplicities b p)
    (hf : (family.map (fun w => w.map cubeScore)).Pairwise (fun a b => ¬a.Perm b))
    (hw : ∀ w∈family, allowedWanted (w.map cubeScore))
    (hm : ∀ w∈family, (∃ t∈w.map cubeScore, t∉a.map cubeScore) ∧
      (∃ t∈w.map cubeScore, t∉b.map cubeScore) ∧ 2*w.length<a.length+b.length)
    (x y z : Int) (hodd : (x+y+z)%2=1) (hc : 0 < fibre (a++b) 0)
    (smaller : ∀ ns : Cube, ns.length < a.length+b.length → 0 < fibre ns 0 →
        fibre ns (doubledTarget x y z) ≤ fibre ns 0)
    (henough : 4*fibre (a++b) 0 ≤ 3*sumN family (occupationCredit (a++b))) :
    fibre (a++b) (doubledTarget x y z) ≤ fibre (a++b) 0 := by
  have hv : doubledTarget x y z ≠ 0 := by
    intro h
    have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
    norm_num [doubledTarget,Pi.zero_apply] at h0 h1 h2
    omega
  have h1 := occupied_marker_family_credit a b family hf hw hm
  have h2 := mixed_residue_credit (a.map cubeScore) (b.map cubeScore) x y z hv haSide hbSide
    (fun ns hn h => smaller ns (by simpa only [List.length_map] using hn) h)
  apply full_odd_from_mixed_credit a b ha hb haSide hbSide haOut hbOut haFull hbFull x y z hodd hc smaller
  dsimp at h2
  omega

#print axioms occupied_marker_family_credit
#print axioms full_odd_from_occupation_credit
/-- The 16 pairs and 48 triples of distinct cube profiles meeting both tetrahedra. -/
def crossCatalogue : List Cube := [
  [0,1], [0,1,2], [0,1,3], [0,1,4], [0,1,5], [0,1,6], [0,1,7], [0,2],
  [0,2,3], [0,2,4], [0,2,5], [0,2,6], [0,2,7], [0,3,4], [0,3,7], [0,4],
  [0,4,5], [0,4,6], [0,4,7], [0,5,7], [0,6,7], [0,7], [1,2,3], [1,2,5],
  [1,2,6], [1,3], [1,3,4], [1,3,5], [1,3,6], [1,3,7], [1,4,5], [1,4,6],
  [1,5], [1,5,6], [1,5,7], [1,6], [1,6,7], [2,3], [2,3,4], [2,3,5],
  [2,3,6], [2,3,7], [2,4,5], [2,4,6], [2,5], [2,5,6], [2,5,7], [2,6],
  [2,6,7], [3,4], [3,4,5], [3,4,6], [3,4,7], [3,5,7], [3,6,7], [3,7],
  [4,5], [4,5,6], [4,5,7], [4,6], [4,6,7], [5,6,7], [5,7], [6,7]
]

def orderedMarker (w : Cube) : Bool :=
  match w with
  | [p,q] => decide (p.val<q.val)
  | [p,q,r] => decide (p.val<q.val ∧ q.val<r.val)
  | _ => false

def crossMarker (w : Cube) : Bool :=
  orderedMarker w && w.any (fun p => decide (bit 105 p.val=1)) &&
    w.any (fun p => decide (bit 150 p.val=1))

theorem cross_catalogue_geometry : crossCatalogue.all crossMarker=true := by decide

theorem cross_catalogue_no_duplicate : crossCatalogue.Pairwise (fun a b => ¬a.Perm b) := by decide

def scoreLabel (s : Score) : Fin 8 := Fin.ofNat 8 (s 0+2*s 1+4*s 2).toNat

theorem scoreLabel_cubeScore : ∀ p : Fin 8, scoreLabel (cubeScore p)=p := by decide

theorem cube_score_perm_reflect (a b : Cube) (h : (a.map cubeScore).Perm (b.map cubeScore)) : a.Perm b := by
  have he := h.map scoreLabel
  simpa [List.map_map,Function.comp_def,scoreLabel_cubeScore] using he

theorem orderedMarker_sound (w : Cube) (h : orderedMarker w=true) :
    allowedWanted (w.map cubeScore) ∧ (w.length=2 ∨ w.length=3) := by
  rcases w with _ | ⟨p,_ | ⟨q,_ | ⟨r,_ | ⟨s,tail⟩⟩⟩⟩
  · simp [orderedMarker] at h
  · simp [orderedMarker] at h
  · exact ⟨Or.inl ⟨p,q,of_decide_eq_true h,rfl⟩,Or.inl rfl⟩
  · have hh : p.val<q.val ∧ q.val<r.val := of_decide_eq_true h
    exact ⟨Or.inr ⟨p,q,r,hh.1,hh.2,rfl⟩,Or.inr rfl⟩
  · simp [orderedMarker] at h

theorem cross_catalogue_allowed (w : Cube) (hw : w∈crossCatalogue) :
    allowedWanted (w.map cubeScore) := by
  have h := List.all_eq_true.mp cross_catalogue_geometry w hw
  obtain ⟨h0,_⟩ := Bool.and_eq_true_iff.mp h
  exact (orderedMarker_sound w (Bool.and_eq_true_iff.mp h0).1).1

theorem cross_catalogue_disjoint_scores :
    (crossCatalogue.map (fun w => w.map cubeScore)).Pairwise (fun a b => ¬a.Perm b) := by
  exact cross_catalogue_no_duplicate.map _ (fun a b h hp => h (cube_score_perm_reflect a b hp))

private theorem side_marker_absent (w : Nat) (a : List Score) (p : Fin 8)
    (ha : oneSide w a) (hp : bit w p.val=0) :
    cubeScore p ∉ a := by
  intro h
  obtain ⟨q,hq,he⟩ := ha (cubeScore p) h
  have hqp := cubeScore_injective he
  subst q
  rw [hp] at hq
  contradiction

theorem cross_catalogue_mixed (a b : Cube) (hA : oneSide 105 (a.map cubeScore))
    (hB : oneSide 150 (b.map cubeScore)) (hsize : 6<a.length+b.length)
    (w : Cube) (hw : w∈crossCatalogue) :
    (∃ t∈w.map cubeScore, t∉a.map cubeScore) ∧
    (∃ t∈w.map cubeScore, t∉b.map cubeScore) ∧ 2*w.length<a.length+b.length := by
  have h := List.all_eq_true.mp cross_catalogue_geometry w hw
  obtain ⟨h0,hb⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hord,ha⟩ := Bool.and_eq_true_iff.mp h0
  obtain ⟨q,hq,he⟩ := List.any_eq_true.mp hb
  obtain ⟨p,hp,hf⟩ := List.any_eq_true.mp ha
  have hp0 := (complementary_tetra_bits p).1 (of_decide_eq_true hf)
  have hq0 := (complementary_tetra_bits q).2 (of_decide_eq_true he)
  refine ⟨⟨cubeScore q,List.mem_map.mpr ⟨q,hq,rfl⟩,side_marker_absent 105 _ q hA hq0⟩,
    ⟨cubeScore p,List.mem_map.mpr ⟨p,hp,rfl⟩,side_marker_absent 150 _ p hB hp0⟩,?_⟩
  have hl := (orderedMarker_sound w hord).2
  omega

def sideSum0 (f : Fin 8→Nat) := f 0+f 3+f 5+f 6
def sideSum1 (f : Fin 8→Nat) := f 1+f 2+f 4+f 7
def sidePairs0 (f : Fin 8→Nat) := f 0*f 3+f 0*f 5+f 0*f 6+f 3*f 5+f 3*f 6+f 5*f 6
def sidePairs1 (f : Fin 8→Nat) := f 1*f 2+f 1*f 4+f 1*f 7+f 2*f 4+f 2*f 7+f 4*f 7

theorem crossCatalogue_polynomial (f : Fin 8→Nat) :
    sumN crossCatalogue (fun w => (w.map f).prod) =
      sideSum0 f*sideSum1 f + sidePairs0 f*sideSum1 f + sideSum0 f*sidePairs1 f := by
  simp only [crossCatalogue,sumN,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,List.sum_cons,List.sum_nil,
    Nat.mul_one,Nat.add_zero,sideSum0,sideSum1,sidePairs0,sidePairs1,Nat.mul_add,Nat.add_mul]
  ac_rfl

#print axioms cross_catalogue_geometry
#print axioms cross_catalogue_no_duplicate
#print axioms cross_catalogue_mixed
#print axioms crossCatalogue_polynomial
private theorem sumN_exchange {α β : Type} (xs : List α) (ys : List β)
    (f : α → β → Nat) : sumN xs (fun x => sumN ys (f x)) = sumN ys (fun y => sumN xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    change 0 = sumN ys (fun _ => 0)
    rw [sumN_zero]
  | cons a xs ih =>
    change sumN ys (f a)+sumN xs (fun x => sumN ys (f x)) =
      sumN ys (fun y => f a y+sumN xs (fun x => f x y))
    rw [ih,sumN_add]

def selectedProduct (xs : Cube) (d : Counts) (p : Fin 8) : Nat :=
  selectedAt xs d p*((multiplicities xs p).toNat-selectedAt xs d p)

def mixedPolynomial (f : Fin 8→Nat) : Nat := sideSum0 f*sideSum1 f + sidePairs0 f*sideSum1 f + sideSum0 f*sidePairs1 f

/-- The full catalogue has exactly the mixed quadratic and cubic polynomial, in each occupation. -/
theorem crossCatalogue_occupation_formula (xs : Cube) :
    sumN crossCatalogue (occupationCredit xs) =
    sumN (uniqueSupport (choiceDeviations xs)) (fun d => if moment d=0 then
      product8 (fun p => choosePascal (multiplicities xs p).toNat (selectedAt xs d p))*
        mixedPolynomial (selectedProduct xs d) else 0) := by
  unfold occupationCredit
  rw [sumN_exchange]
  apply sum_congr_mem
  intro d hd
  by_cases h : moment d=0
  · simp only [if_pos h,sumN_mul_const_left,occupationMarks]
    rw [crossCatalogue_polynomial]
    rfl
  · simp only [if_neg h,sumN_zero]

/-- The two K44 reserves in the conventional S and J form, using the exact occupation weights. -/
theorem k44_cross_catalogue_credit (a b : Cube)
    (hA : oneSide 105 (a.map cubeScore)) (hB : oneSide 150 (b.map cubeScore)) (hsize : 6<a.length+b.length) :
    3*sumN (uniqueSupport (choiceDeviations (a++b))) (fun d => if moment d=0 then
      product8 (fun p => choosePascal (multiplicities (a++b) p).toNat (selectedAt (a++b) d p))*
        mixedPolynomial (selectedProduct (a++b) d) else 0) ≤
      mixedSum (a.map cubeScore) (b.map cubeScore) pairCredit + mixedSum (a.map cubeScore) (b.map cubeScore) tripleCredit := by
  rw [← crossCatalogue_occupation_formula]
  exact occupied_marker_family_credit a b crossCatalogue cross_catalogue_disjoint_scores cross_catalogue_allowed
    (cross_catalogue_mixed a b hA hB hsize)

theorem signed_convolution_distinct (xs ys : List Score) (v : Score) :
    signed (xs++ys) v = sumN (distinctScores xs) (fun u => signed xs u*signed ys (v-u)) := by
  rw [signed_append_shift, shiftSum_choiceScores, sumN_by_uniqueSupport]
  unfold distinctScores
  apply sum_congr_mem
  intro u hu
  rw [fibre_counts_labelled_choices xs u]
  rfl

/-- Cauchy–Schwarz for the convolution of two arbitrary labelled score lists. -/
theorem signed_centre_cauchy (xs ys : List Score) :
    signed (xs++ys) 0 ^ 2 ≤ signed (xs++xs) 0 * signed (ys++ys) 0 := by
  let S := distinctScores xs
  let U := distinctScores ys
  let f := signed xs
  let g := signed ys
  let T := S.filter (fun t => decide (t∈U))
  have hf (t : Score) (h : t∉U) : g t=0 := by
    change signed ys t=0
    rw [fibre_counts_labelled_choices]
    exact multiplicity_of_absent _ _ (fun ht => h ((mem_uniqueSupport _ _).mpr ht))
  have hn : T.Nodup := List.Nodup.sublist (List.filter_sublist ..) (nodup_uniqueSupport _)
  have hs : ∀ t∈T, t∈U := by
    intro t ht
    exact of_decide_eq_true (List.mem_filter.mp ht).2
  have hz (u : Score) (h : decide (u∈U)=false) : g u*g u=0 := by
    have hm : u∉U := by intro hmem; simp [hmem] at h
    simp [hf u hm]
  have hnorm : sumN S (fun u => g u*g u) ≤ sumN U (fun u => g u*g u) := by
    have hT := sumN_nodup_subset T U (fun u => g u*g u) hn hs
    unfold T at hT
    rwa [sumN_zero_filter _ _ _ hz] at hT
  have h0 : signed (xs++xs) 0=sumN S (fun u => f u*f u) := by
    rw [signed_autocorrelation]
    simp only [zero_sub,signed_complement]
    rfl
  have h1 : signed (ys++ys) 0=sumN U (fun u => g u*g u) := by
    rw [signed_autocorrelation]
    simp only [zero_sub,signed_complement]
    rfl
  have h2 : signed (xs++ys) 0=sumN S (fun u => f u*g u) := by
    rw [signed_convolution_distinct]
    simp only [zero_sub,signed_complement]
    rfl
  rw [h0,h1,h2]
  exact le_trans (cauchy_nat S f g) (Nat.mul_le_mul_left _ hnorm)

theorem multiplicities_append (xs ys : Cube) : multiplicities (xs++ys)=multiplicities xs+multiplicities ys := by
  induction xs with
  | nil => simp [multiplicities]
  | cons a xs ih => simp only [List.cons_append,multiplicities,ih]; ac_rfl

def doubledCentralProduct (xs : Cube) : Nat := product8 (fun p =>
  let n := (multiplicities xs p).toNat
  choosePascal (2*n) n)

/-- Affine independence makes the centre of a duplicated tetrahedron a single occupation. -/
theorem tetra_doubled_central_product (xs : Cube) (w : Fin 256) (hw : tetraWords.contains w.val)
    (hout : ∀ p : Fin 8, bit w.val p.val=0 → multiplicities xs p=0) :
    fibre (xs++xs) 0=doubledCentralProduct xs := by
  have hcounts (p : Fin 8) : multiplicities (xs++xs) p = 2*multiplicities xs p := by
    simp only [multiplicities_append,Pi.add_apply]
    omega
  have ha (p : Fin 8) (hp : bit w.val p.val=0) : multiplicities (xs++xs) p=0 := by rw [hcounts,hout p hp]; decide
  have hd : admissible (multiplicities (xs++xs)) 0 := by
    intro p
    have hnon := multiplicities_nonneg xs p
    simp only [Pi.zero_apply,abs_zero,Int.zero_emod,hcounts]
    omega
  have hf := tetra_fibre_weight (xs++xs) w hw ha 0 hd
  rw [moment_zero] at hf
  rw [hf]
  unfold doubledCentralProduct
  congr 1
  funext p
  have hnon := multiplicities_nonneg xs p
  unfold selectedAt
  simp only [hcounts,Pi.zero_apply,add_zero]
  have h1 : (2*multiplicities xs p).toNat=2*(multiplicities xs p).toNat := by omega
  have h2 : ((2*multiplicities xs p)/2).toNat=(multiplicities xs p).toNat := by omega
  rw [h1,h2]

/-- The squared upper bound used for the small mixed forms. -/
theorem central_fibre_tetra_cauchy (a b : Cube) (wa wb : Fin 256)
    (hwa : tetraWords.contains wa.val) (hwb : tetraWords.contains wb.val)
    (hao : ∀ p : Fin 8, bit wa.val p.val=0 → multiplicities a p=0)
    (hbo : ∀ p : Fin 8, bit wb.val p.val=0 → multiplicities b p=0) :
    fibre (a++b) 0 ^ 2 ≤ doubledCentralProduct a * doubledCentralProduct b := by
  rw [← tetra_doubled_central_product a wa hwa hao, ← tetra_doubled_central_product b wb hwb hbo]
  simpa only [fibre,List.map_append] using signed_centre_cauchy (a.map cubeScore) (b.map cubeScore)

#print axioms crossCatalogue_occupation_formula
#print axioms k44_cross_catalogue_credit
#print axioms signed_centre_cauchy
#print axioms central_fibre_tetra_cauchy
/-- The contribution u(n) at a modal binomial occupation. -/
def modeU (n : Nat) : Nat := n*n/4

def fourEvenCount (f : Fin 4 → Nat) : Nat :=
  ([f 0,f 1,f 2,f 3]).countP (fun n => decide (n%2=0))

def fourModalSum (f : Fin 4 → Nat) : Nat := modeU (f 0)+modeU (f 1)+modeU (f 2)+modeU (f 3)

set_option maxRecDepth 8192 in
/-- Exact small-type arithmetic, with the Cauchy–Schwarz denominator cleared. -/
theorem small_mixed_factor_table : ∀ a b c d : Fin 5,
    0<a.val → 0<b.val → 0<c.val → 0<d.val →
    ([a.val,b.val,c.val,d.val]).countP (fun n => decide (n%2=0))=2 →
    modeU a.val+modeU b.val+modeU c.val+modeU d.val≤5 →
    3*(choosePascal (2*a.val) a.val * choosePascal (2*b.val) b.val *
      choosePascal (2*c.val) c.val * choosePascal (2*d.val) d.val) ≤
    35*(middleCoeff a.val*middleCoeff b.val*middleCoeff c.val*middleCoeff d.val)^2 := by decide

/-- The small Cauchy–Schwarz bound on one tetrahedral factor. -/
theorem small_mixed_tetra_factor (xs : Cube) (w : Fin 256) (hw : tetraWords.contains w.val)
    (hout : ∀ p : Fin 8, bit w.val p.val=0 → multiplicities xs p=0)
    (hfull : ∀ p : Fin 8, bit w.val p.val=1 → 0 < multiplicities xs p)
    (he : fourEvenCount (fun i => (multiplicities xs (tetraProfile w.val i)).toNat)=2)
    (hu : fourModalSum (fun i => (multiplicities xs (tetraProfile w.val i)).toNat)≤5) :
    3*doubledCentralProduct xs ≤ 35*(modalProduct xs)^2 := by
  let n : Fin 4→Nat := fun i => (multiplicities xs (tetraProfile w.val i)).toNat
  have hn (i : Fin 4) : 0<n i := by
    have h := hfull (tetraProfile w.val i) (tetraProfile_inside w hw i)
    unfold n
    omega
  have hU (i : Fin 4) : modeU (n i)≤5 := by
    change fourModalSum n≤5 at hu
    unfold fourModalSum at hu
    rcases finFour i with rfl | rfl | rfl | rfl <;> omega
  have hlt (i : Fin 4) : n i<5 := by
    by_contra hb
    have he := Nat.mul_le_mul (show 5≤n i by omega) (show 5≤n i by omega)
    have hh := hU i
    unfold modeU at hh
    omega
  have hA : doubledCentralProduct xs = product4 (fun i => choosePascal (2*n i) (n i)) := by
    unfold doubledCentralProduct
    exact product_on_tetra w hw _ (fun p hp => by simp [hout p hp,choosePascal])
  have hH : modalProduct xs = product4 (fun i => middleCoeff (n i)) := by
    unfold modalProduct
    exact product_on_tetra w hw _ (fun p hp => by simp [hout p hp,choosePascal])
  rw [hA,hH]
  exact small_mixed_factor_table ⟨n 0,hlt 0⟩ ⟨n 1,hlt 1⟩ ⟨n 2,hlt 2⟩ ⟨n 3,hlt 3⟩
    (hn 0) (hn 1) (hn 2) (hn 3) he hu

/-- The numerical implication for two small tetrahedra, formulated without division. -/
theorem small_mixed_cauchy_envelope (F A B H K : Nat)
    (hc : F^2≤A*B) (ha : 3*A≤35*H^2) (hb : 3*B≤35*K^2) : 3*F≤35*(H*K) := by
  have hs : (3*F)^2≤(35*(H*K))^2 := by
    calc
      (3*F)^2 =9*F^2 := by grind
      _ ≤ 9*(A*B) := Nat.mul_le_mul_left _ hc
      _ = (3*A)*(3*B) := by grind
      _ ≤ (35*H^2)*(35*K^2) := Nat.mul_le_mul ha hb
      _ = (35*(H*K))^2 := by grind
  by_contra hn
  have h := Nat.pow_lt_pow_left (show 35*(H*K)<3*F by omega) (by decide : 2≠0)
  omega

theorem small_mixed_credit_margin (F H L : Nat) (hf : 3*F≤35*H) (hl : 16*H≤L) : 4*F≤3*L := by omega

#print axioms small_mixed_factor_table
#print axioms small_mixed_tetra_factor
#print axioms small_mixed_cauchy_envelope
#print axioms small_mixed_credit_margin
/-- The selected-unselected product at a middle occupation equals floor(n²/4). -/
theorem modeU_middle (n : Nat) : modeU n=(n/2)*(n-n/2) := by
  let m := n/2
  change n*n/4=m*(n-m)
  by_cases h : n%2=0
  · have he : n=2*m := by unfold m; omega
    have hb : n-m=m := by omega
    have hsq : n*n=4*(m*m) := by rw [he]; grind
    rw [hb,hsq]
    omega
  · have he : n=2*m+1 := by unfold m; omega
    have hb : n-m=m+1 := by omega
    have hsq : n*n=4*(m*(m+1))+1 := by rw [he]; grind
    rw [hb,hsq]
    omega

theorem selectedProduct_modal (xs : Cube) (d : Counts) (hd : admissible (multiplicities xs) d)
    (hm : ∀ p, |d p|≤multiplicities xs p%2) (p : Fin 8) :
    selectedProduct xs d p = modeU (multiplicities xs p).toNat := by
  let n := (multiplicities xs p).toNat
  have hn : (n : Int)=multiplicities xs p := Int.toNat_of_nonneg (multiplicities_nonneg xs p)
  have hp := (hd p).2
  obtain ⟨hl,hu⟩ := abs_le.mp (hm p)
  have hs : selectedAt xs d p=n/2 ∨ selectedAt xs d p=n-n/2 := by
    change ((multiplicities xs p+d p)/2).toNat=n/2 ∨ ((multiplicities xs p+d p)/2).toNat=n-n/2
    omega
  change selectedAt xs d p*(n-selectedAt xs d p)=modeU n
  rw [modeU_middle]
  rcases hs with h | h
  · rw [h]
  · have he : n-(n-n/2)=n/2 := by omega
    rw [h,he,Nat.mul_comm]

def catalogueWorth (xs : Cube) : Nat := mixedPolynomial (fun p=>modeU (multiplicities xs p).toNat)

/-- The mixed-word modes now contribute their exact K44 weights in the full catalogue. -/
theorem two_modes_k44_weight (xs : Cube)
    (he : evenWord (parityBits (multiplicities xs)) && !(tetraWords.contains (parityBits (multiplicities xs))))
    (ho : ∃ p, multiplicities xs p%2=1) :
    2*(modalProduct xs*catalogueWorth xs) ≤ sumN crossCatalogue (occupationCredit xs) := by
  obtain ⟨d,hd,hn,hc,hcn,hne,hm⟩ := modal_opposites (multiplicities xs) (multiplicities_nonneg xs) he ho
  let ds := uniqueSupport (choiceDeviations xs)
  let W : Counts → Nat := fun z => if moment z=0 then
    product8 (fun p => choosePascal (multiplicities xs p).toNat (selectedAt xs z p))*
      mixedPolynomial (selectedProduct xs z) else 0
  have hd' : d∈ds := (mem_uniqueSupport _ _).mpr ((labelled_occupation_admissible xs d).mpr hd)
  have hn' : -d∈ds := (mem_uniqueSupport _ _).mpr ((labelled_occupation_admissible xs (-d)).mpr hn)
  have h := sumN_two_le ds W d (-d) hd' hn' hne
  have hw (z : Counts) (hza : admissible (multiplicities xs) z) (hz0 : moment z=0)
      (hz : ∀ p, |z p|≤multiplicities xs p%2) : W z=modalProduct xs*catalogueWorth xs := by
    unfold W catalogueWorth
    rw [if_pos hz0, ← occupationCount_binomial xs z hza, modal_occupation_weight xs z hza hz]
    have hp : selectedProduct xs z = fun p => modeU (multiplicities xs p).toNat := funext (selectedProduct_modal xs z hza hz)
    rw [hp]
  have hmn (p : Fin 8) : |(-d) p|≤multiplicities xs p%2 := by
    simpa only [Pi.neg_apply,abs_neg] using hm p
  rw [hw d hd hc hm,hw (-d) hn hcn hmn] at h
  rw [crossCatalogue_occupation_formula]
  change 2*(modalProduct xs*catalogueWorth xs)≤sumN ds W
  omega

#print axioms modeU_middle
#print axioms selectedProduct_modal
#print axioms two_modes_k44_weight
set_option maxRecDepth 8192 in
/-- The catalogue contains every sorted, mixed pair and triple. -/
theorem cross_catalogue_pairs_complete : ∀ p q : Fin 8,
    crossMarker [p,q]=true → [p,q]∈crossCatalogue := by decide

set_option maxRecDepth 8192 in
theorem cross_catalogue_triples_complete : ∀ p q r : Fin 8,
    crossMarker [p,q,r]=true → [p,q,r]∈crossCatalogue := by decide

#print axioms cross_catalogue_pairs_complete
#print axioms cross_catalogue_triples_complete
/-- Products belonging to disjoint profile supports multiply. -/
theorem modalProduct_disjoint_append (a b : Cube)
    (h : ∀ p, multiplicities a p=0 ∨ multiplicities b p=0) :
    modalProduct (a++b)=modalProduct a*modalProduct b := by
  let ca : Fin 8→Nat := fun p => middleCoeff (multiplicities a p).toNat
  let cb : Fin 8→Nat := fun p => middleCoeff (multiplicities b p).toNat
  have he (p : Fin 8) : middleCoeff (multiplicities (a++b) p).toNat = ca p*cb p := by
    rw [multiplicities_append]
    rcases h p with hz | hz <;> simp [ca,cb,middleCoeff,Pi.add_apply,hz,choosePascal]
  change product8 (fun p => middleCoeff (multiplicities (a++b) p).toNat) = product8 ca*product8 cb
  simp only [he,product8]
  ac_rfl

theorem oppositeSupport_zero : ∀ p : Fin 8, bit 105 p.val=0 ∨ bit 150 p.val=0 := by decide

def fourModalPairs (f : Fin 4 → Nat) : Nat :=
  modeU (f 0)*modeU (f 1)+modeU (f 0)*modeU (f 2)+modeU (f 0)*modeU (f 3)+
  modeU (f 1)*modeU (f 2)+modeU (f 1)*modeU (f 3)+modeU (f 2)*modeU (f 3)

set_option maxRecDepth 8192 in
theorem small_mixed_sums_table : ∀ a b c d : Fin 5,
    0<a.val → 0<b.val → 0<c.val → 0<d.val →
    ([a.val,b.val,c.val,d.val]).countP (fun n => decide (n%2=0))=2 →
    2≤modeU a.val+modeU b.val+modeU c.val+modeU d.val ∧
    1≤modeU a.val*modeU b.val+modeU a.val*modeU c.val+modeU a.val*modeU d.val+
        modeU b.val*modeU c.val+modeU b.val*modeU d.val+modeU c.val*modeU d.val := by decide

theorem small_mixed_sums (n : Fin 4→Nat) (hn : ∀ i, 0<n i)
    (he : fourEvenCount n=2) (hu : fourModalSum n≤5) :
    2≤fourModalSum n ∧ 1≤fourModalPairs n := by
  have hU (i : Fin 4) : modeU (n i)≤5 := by
    unfold fourModalSum at hu
    rcases finFour i with rfl | rfl | rfl | rfl <;> omega
  have hlt (i : Fin 4) : n i<5 := by
    by_contra hb
    have he := Nat.mul_le_mul (show 5≤n i by omega) (show 5≤n i by omega)
    have hh := hU i
    unfold modeU at hh
    omega
  exact small_mixed_sums_table ⟨n 0,hlt 0⟩ ⟨n 1,hlt 1⟩ ⟨n 2,hlt 2⟩ ⟨n 3,hlt 3⟩
    (hn 0) (hn 1) (hn 2) (hn 3) he

/-- On the two complementary supports the catalogue polynomial is the expected
quadratic and cubic polynomial in the two separate tetrahedral mode weights. -/
theorem catalogueWorth_split (a b : Cube)
    (hao : ∀ p : Fin 8, bit 105 p.val=0 → multiplicities a p=0)
    (hbo : ∀ p : Fin 8, bit 150 p.val=0 → multiplicities b p=0) :
    let na : Fin 4→Nat := fun i => (multiplicities a (tetraProfile 105 i)).toNat
    let nb : Fin 4→Nat := fun i => (multiplicities b (tetraProfile 150 i)).toNat
    catalogueWorth (a++b)=fourModalSum na*fourModalSum nb +
      fourModalPairs na*fourModalSum nb + fourModalSum na*fourModalPairs nb := by
  have ha (p : Fin 8) (hp : bit 105 p.val=1) : multiplicities (a++b) p=multiplicities a p := by
    rw [multiplicities_append,Pi.add_apply,hbo p ((complementary_tetra_bits p).1 hp),add_zero]
  have hb (p : Fin 8) (hp : bit 150 p.val=1) : multiplicities (a++b) p=multiplicities b p := by
    rw [multiplicities_append,Pi.add_apply,hao p ((complementary_tetra_bits p).2 hp),zero_add]
  have ha0 := ha 0 (by decide); have ha3 := ha 3 (by decide)
  have ha5 := ha 5 (by decide); have ha6 := ha 6 (by decide)
  have hb1 := hb 1 (by decide); have hb2 := hb 2 (by decide)
  have hb4 := hb 4 (by decide); have hb7 := hb 7 (by decide)
  simp only [catalogueWorth,mixedPolynomial,sideSum0,sideSum1,sidePairs0,sidePairs1,ha0,ha3,ha5,ha6,hb1,hb2,hb4,hb7]
  rfl

/-- Closure of the small mixed branch at the odd target in the minimality argument.
Its assumptions make the parities and the two finite mixed-size conditions explicit. -/
theorem small_mixed_odd_centre (a b : Cube)
    (ha : a≠[]) (hb : b≠[])
    (hA : oneSide 105 (a.map cubeScore)) (hB : oneSide 150 (b.map cubeScore))
    (hao : ∀ p : Fin 8, bit 105 p.val=0 → multiplicities a p=0)
    (hbo : ∀ p : Fin 8, bit 150 p.val=0 → multiplicities b p=0)
    (haf : ∀ p : Fin 8, bit 105 p.val=1 → 0<multiplicities a p)
    (hbf : ∀ p : Fin 8, bit 150 p.val=1 → 0<multiplicities b p)
    (hea : fourEvenCount (fun i => (multiplicities a (tetraProfile 105 i)).toNat)=2)
    (heb : fourEvenCount (fun i => (multiplicities b (tetraProfile 150 i)).toNat)=2)
    (hua : fourModalSum (fun i => (multiplicities a (tetraProfile 105 i)).toNat)≤5)
    (hub : fourModalSum (fun i => (multiplicities b (tetraProfile 150 i)).toNat)≤5)
    (hsize : 6<a.length+b.length)
    (hm : evenWord (parityBits (multiplicities (a++b))) && !(tetraWords.contains (parityBits (multiplicities (a++b)))))
    (hoddprofile : ∃ p, multiplicities (a++b) p%2=1)
    (x y z : Int) (hodd : (x+y+z)%2=1) (hc : 0 < fibre (a++b) 0)
    (smaller : ∀ ns : Cube, ns.length < a.length+b.length → 0 < fibre ns 0 →
        fibre ns (doubledTarget x y z) ≤ fibre ns 0) :
    fibre (a++b) (doubledTarget x y z) ≤ fibre (a++b) 0 := by
  have hH : modalProduct (a++b)=modalProduct a*modalProduct b := by
    apply modalProduct_disjoint_append
    intro p
    exact (oppositeSupport_zero p).elim (fun h => Or.inl (hao p h)) (fun h => Or.inr (hbo p h))
  have hFa := small_mixed_tetra_factor a ⟨105,by decide⟩ (by decide) hao haf hea hua
  have hFb := small_mixed_tetra_factor b ⟨150,by decide⟩ (by decide) hbo hbf heb hub
  have hFC := central_fibre_tetra_cauchy a b ⟨105,by decide⟩ ⟨150,by decide⟩ (by decide) (by decide) hao hbo
  have hF := small_mixed_cauchy_envelope _ _ _ _ _ hFC hFa hFb
  rw [← hH] at hF
  have hna (i : Fin 4) : 0<(multiplicities a (tetraProfile 105 i)).toNat := by
    have := haf (tetraProfile 105 i) (tetraProfile_inside ⟨105,by decide⟩ (by decide) i)
    omega
  have hnb (i : Fin 4) : 0<(multiplicities b (tetraProfile 150 i)).toNat := by
    have := hbf (tetraProfile 150 i) (tetraProfile_inside ⟨150,by decide⟩ (by decide) i)
    omega
  obtain ⟨hua',hja⟩ := small_mixed_sums _ hna hea hua
  obtain ⟨hub',hjb⟩ := small_mixed_sums _ hnb heb hub
  have hP : 8≤catalogueWorth (a++b) := by
    rw [catalogueWorth_split a b hao hbo]
    have h1 := Nat.mul_le_mul hua' hub'
    have h2 := Nat.mul_le_mul hja hub'
    have h3 := Nat.mul_le_mul hua' hjb
    omega
  have hTwo := two_modes_k44_weight (a++b) hm hoddprofile
  have hL : 16*modalProduct (a++b)≤sumN crossCatalogue (occupationCredit (a++b)) := by
    have hh := Nat.mul_le_mul_left (modalProduct (a++b)) hP
    calc
      16*modalProduct (a++b)=2*(modalProduct (a++b)*8) := by grind
      _ ≤ 2*(modalProduct (a++b)*catalogueWorth (a++b)) := Nat.mul_le_mul_left _ hh
      _ ≤ _ := hTwo
  exact full_odd_from_occupation_credit a b crossCatalogue ha hb hA hB hao hbo haf hbf
    cross_catalogue_disjoint_scores cross_catalogue_allowed (cross_catalogue_mixed a b hA hB hsize)
    x y z hodd hc smaller (small_mixed_credit_margin _ _ _ hF hL)

#print axioms catalogueWorth_split
#print axioms small_mixed_odd_centre
/-- The subtracted even flag in the central fourth-power envelope. -/
theorem modeU_charge (n : Nat) (h : 0<n) :
    modeU n=middleCharge n+(if n%2=0 then 1 else 0) := by
  let m := n/2
  by_cases hp : n%2=0
  · have hn : n=2*m := by unfold m; omega
    have hb : n-m=m := by omega
    have hm : 1≤m := by omega
    have hs : 1≤m*m := by simpa using Nat.mul_le_mul hm hm
    rw [modeU_middle]
    change m*(n-m)=(if n%2=0 then m*m-1 else m*(m+1))+(if n%2=0 then 1 else 0)
    rw [hb,if_pos hp,if_pos hp]
    omega
  · have hn : n=2*m+1 := by unfold m; omega
    have hb : n-m=m+1 := by omega
    rw [modeU_middle]
    change m*(n-m)=(if n%2=0 then m*m-1 else m*(m+1))+(if n%2=0 then 1 else 0)
    simp only [hb,if_neg hp,Nat.add_zero]

theorem tetraCharge_modeU (xs : Cube) (w : Fin 256) (hw : tetraWords.contains w.val)
    (hf : ∀ p : Fin 8, bit w.val p.val=1 → 0<multiplicities xs p) :
    let n := fun i : Fin 4 => (multiplicities xs (tetraProfile w.val i)).toNat
    fourModalSum n=tetraCharge xs w.val+fourEvenCount n := by
  let n := fun i : Fin 4 => (multiplicities xs (tetraProfile w.val i)).toNat
  have hn (i : Fin 4) : 0<n i := by
    have := hf (tetraProfile w.val i) (tetraProfile_inside w hw i)
    unfold n
    omega
  change fourModalSum n=tetraCharge xs w.val+fourEvenCount n
  unfold fourModalSum
  rw [modeU_charge _ (hn 0),modeU_charge _ (hn 1),modeU_charge _ (hn 2),modeU_charge _ (hn 3)]
  simp only [tetraCharge,fourEvenCount,List.countP_cons,List.countP_nil,decide_eq_true_eq]
  ac_rfl

theorem mixed_large_margin (F H L U V : Nat) (hf : F≤8*V*H) (hl : 2*(H*(U*V))≤L)
    (hu : 6≤U) : 4*F≤3*L := by
  calc
    4*F ≤ 4*(8*V*H) := Nat.mul_le_mul_left _ hf
    _ = 32*(V*H) := by grind
    _ ≤ 36*(V*H) := Nat.mul_le_mul_right _ (by decide)
    _ = 6*(H*(6*V)) := by grind
    _ ≤ 6*(H*(U*V)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hu))
    _ = 3*(2*(H*(U*V))) := by grind
    _ ≤ 3*L := Nat.mul_le_mul_left _ hl

/-- Closure of mixed full support at any odd target in the minimality argument.
The two small factors use Cauchy–Schwarz; all other sizes use the universal envelope. -/
theorem mixed_odd_centre (a b : Cube)
    (ha : a≠[]) (hb : b≠[])
    (hA : oneSide 105 (a.map cubeScore)) (hB : oneSide 150 (b.map cubeScore))
    (hao : ∀ p : Fin 8, bit 105 p.val=0 → multiplicities a p=0)
    (hbo : ∀ p : Fin 8, bit 150 p.val=0 → multiplicities b p=0)
    (haf : ∀ p : Fin 8, bit 105 p.val=1 → 0<multiplicities a p)
    (hbf : ∀ p : Fin 8, bit 150 p.val=1 → 0<multiplicities b p)
    (hea : fourEvenCount (fun i => (multiplicities a (tetraProfile 105 i)).toNat)=2)
    (heb : fourEvenCount (fun i => (multiplicities b (tetraProfile 150 i)).toNat)=2)
    (hsize : 6<a.length+b.length)
    (hm : evenWord (parityBits (multiplicities (a++b))) && !(tetraWords.contains (parityBits (multiplicities (a++b)))))
    (hoddprofile : ∃ p, multiplicities (a++b) p%2=1)
    (x y z : Int) (hodd : (x+y+z)%2=1) (hc : 0 < fibre (a++b) 0)
    (smaller : ∀ ns : Cube, ns.length < a.length+b.length → 0 < fibre ns 0 →
        fibre ns (doubledTarget x y z) ≤ fibre ns 0) :
    fibre (a++b) (doubledTarget x y z) ≤ fibre (a++b) 0 := by
  let U := fourModalSum (fun i => (multiplicities a (tetraProfile 105 i)).toNat)
  let V := fourModalSum (fun i => (multiplicities b (tetraProfile 150 i)).toNat)
  by_cases hs : U≤5 ∧ V≤5
  · exact small_mixed_odd_centre a b ha hb hA hB hao hbo haf hbf hea heb hs.1 hs.2
      hsize hm hoddprofile x y z hodd hc smaller
  · let H := modalProduct (a++b)
    let L := sumN crossCatalogue (occupationCredit (a++b))
    have hH : H=modalProduct a*modalProduct b := by
      apply modalProduct_disjoint_append
      intro p
      exact (oppositeSupport_zero p).elim (fun h => Or.inl (hao p h)) (fun h => Or.inr (hbo p h))
    have hCa := tetraCharge_modeU a ⟨105,by decide⟩ (by decide) haf
    have hCb := tetraCharge_modeU b ⟨150,by decide⟩ (by decide) hbf
    change U=tetraCharge a 105+fourEvenCount (fun i => (multiplicities a (tetraProfile 105 i)).toNat) at hCa
    change V=tetraCharge b 150+fourEvenCount (fun i => (multiplicities b (tetraProfile 150 i)).toNat) at hCb
    rw [hea] at hCa
    rw [heb] at hCb
    have hFa : fibre (a++b) 0≤8*U*H := by
      have he := central_fibre_tetra_envelope a b ⟨105,by decide⟩ ⟨150,by decide⟩ (by decide) (by decide) hao hbo haf
      change fibre (a++b) 0≤(16+8*tetraCharge a 105)*(modalProduct a*modalProduct b) at he
      rwa [← hH,show 16+8*tetraCharge a 105=8*U by omega] at he
    have hFb : fibre (a++b) 0≤8*V*H := by
      have he := central_fibre_tetra_envelope b a ⟨150,by decide⟩ ⟨105,by decide⟩ (by decide) (by decide) hbo hao hbf
      change fibre (b++a) 0≤(16+8*tetraCharge b 150)*(modalProduct b*modalProduct a) at he
      have hp : fibre (b++a) 0=fibre (a++b) 0 := by
        unfold fibre
        rw [signed_perm (List.perm_append_comm.map cubeScore) 0]
      rwa [hp,Nat.mul_comm (modalProduct b),← hH,show 16+8*tetraCharge b 150=8*V by omega] at he
    have hP : U*V≤catalogueWorth (a++b) := by
      rw [catalogueWorth_split a b hao hbo]
      dsimp only [U,V]
      omega
    have hL : 2*(H*(U*V))≤L := by
      exact le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left H hP)) (two_modes_k44_weight (a++b) hm hoddprofile)
    have hEnough : 4*fibre (a++b) 0≤3*L := by
      by_cases hu : 6≤U
      · exact mixed_large_margin _ _ _ _ _ hFb hL hu
      · have hv : 6≤V := by omega
        rw [Nat.mul_comm U V] at hL
        exact mixed_large_margin _ _ _ _ _ hFa hL hv
    exact full_odd_from_occupation_credit a b crossCatalogue ha hb hA hB hao hbo haf hbf
      cross_catalogue_disjoint_scores cross_catalogue_allowed (cross_catalogue_mixed a b hA hB hsize)
      x y z hodd hc smaller hEnough

#print axioms modeU_charge
#print axioms mixed_odd_centre
end
end CF028




















namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section
local instance : DecidableEq Score := Classical.decEq _
local instance : DecidableEq Counts := Classical.decEq _

private theorem sumN_subset_nodup {α : Type} [DecidableEq α] (xs ys : List α) (f : α → Nat)
    (hn : xs.Nodup) (hs : ∀ a∈xs, a∈ys) : sumN xs f≤sumN ys f := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    have ha := hs a (List.mem_cons_self ..)
    rw [sumN_perm (List.perm_cons_erase ha) f]
    change f a+sumN xs f≤f a+sumN (ys.erase a) f
    apply Nat.add_le_add_left
    obtain ⟨hna,hnx⟩ := List.nodup_cons.mp hn
    apply ih _ hnx
    intro t ht
    exact (List.mem_erase_of_ne (by intro h; exact hna (h ▸ ht))).mpr (hs t (List.mem_cons_of_mem _ ht))

private theorem map_injective_nodup {α β : Type} (f : α→β) (hf : Function.Injective f)
    (xs : List α) (hn : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha,hs⟩ := List.nodup_cons.mp hn
    apply List.nodup_cons.mpr
    refine ⟨?_,ih hs⟩
    intro hm
    obtain ⟨b,hb,he⟩ := List.mem_map.mp hm
    exact ha (hf he ▸ hb)

private theorem sumN_constant {α : Type} (xs : List α) (k : Nat) :
    sumN xs (fun _ => k) = xs.length*k := by
  induction xs with
  | nil => simp [sumN]
  | cons a xs ih =>
    change k+sumN xs (fun _ => k) = (xs.length+1)*k
    rw [ih,Nat.add_mul,Nat.one_mul,Nat.add_comm]

/-- The actual occupation contribution in the full cross catalogue. -/
def catalogueSummand (xs : Cube) (d : Counts) : Nat :=
  if moment d=0 then product8 (fun p => choosePascal (multiplicities xs p).toNat (selectedAt xs d p)) *
    mixedPolynomial (selectedProduct xs d) else 0

/-- Selecting any injective list of admissible occupation witnesses gives a lower bound. -/
theorem lower_by_occupations {α : Type} (xs : Cube) (indices : List α) (hnd : indices.Nodup)
    (d : α → Counts) (hinj : Function.Injective d)
    (had : ∀ i∈indices, admissible (multiplicities xs) (d i)) (k : Nat)
    (hk : ∀ i∈indices, k≤catalogueSummand xs (d i)) :
    indices.length*k≤sumN crossCatalogue (occupationCredit xs) := by
  let ds := uniqueSupport (choiceDeviations xs)
  have hs : ∀ t∈indices.map d, t∈ds := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
    exact (mem_uniqueSupport _ _).mpr ((labelled_occupation_admissible xs (d i)).mpr (had i hi))
  have hsub := sumN_subset_nodup (indices.map d) ds (catalogueSummand xs)
    (map_injective_nodup d hinj indices hnd) hs
  rw [sumN_map] at hsub
  have hlow := sumN_mono indices (fun _ => k) (fun i => catalogueSummand xs (d i)) hk
  rw [sumN_constant] at hlow
  rw [crossCatalogue_occupation_formula]
  exact le_trans hlow hsub

/-- The eight F4 modes all supply the full modal weight in the catalogue. -/
theorem eight_modes_k44_weight (xs : Cube) (hodd : ∀ p : Fin 8, multiplicities xs p % 2=1) :
    8*(modalProduct xs*catalogueWorth xs) ≤ sumN crossCatalogue (occupationCredit xs) := by
  obtain ⟨hmodes,hdist⟩ := f4_modes_certificate
  let ix : List (Fin 8) := [0,1,2,3,4,5,6,7]
  have hinj : Function.Injective f4Deviation := by
    intro i j h
    by_contra hn
    obtain ⟨p,hp⟩ := hdist i j hn
    exact hp (congrFun h p)
  have had (i : Fin 8) : admissible (multiplicities xs) (f4Deviation i) := by
    intro p
    have ⟨habs,hpar⟩ := (hmodes i).1 p
    have hp := hodd p
    have hn := multiplicities_nonneg xs p
    exact ⟨by omega,hpar.trans hp.symm⟩
  have hmodal (i : Fin 8) : ∀ p, |f4Deviation i p|≤multiplicities xs p%2 := by
    intro p
    rw [(hmodes i).1 p |>.1,hodd]
  have hval (i : Fin 8) : catalogueSummand xs (f4Deviation i)=modalProduct xs*catalogueWorth xs := by
    have h0 : moment (f4Deviation i)=0 := funext (hmodes i).2
    unfold catalogueSummand catalogueWorth
    rw [if_pos h0, ← occupationCount_binomial xs _ (had i), modal_occupation_weight xs _ (had i) (hmodal i)]
    have he : selectedProduct xs (f4Deviation i) = fun p=>modeU (multiplicities xs p).toNat :=
      funext (selectedProduct_modal xs _ (had i) (hmodal i))
    rw [he]
  exact lower_by_occupations xs ix (by decide) f4Deviation hinj (fun i _ => had i) _
    (fun i _ => Nat.le_of_eq (hval i).symm)

private theorem tetra_modal_product (xs : Cube) (w : Fin 256) (hw : tetraWords.contains w.val)
    (hout : ∀ p : Fin 8, bit w.val p.val=0 → multiplicities xs p=0) :
    modalProduct xs = product4 (fun i => middleCoeff (multiplicities xs (tetraProfile w.val i)).toNat) := by
  unfold modalProduct
  exact product_on_tetra w hw _ (fun p hp => by simp [hout p hp,choosePascal])

private theorem tetra_total_power (xs : Cube) (w : Fin 256) (hw : tetraWords.contains w.val)
    (hout : ∀ p : Fin 8, bit w.val p.val=0 → multiplicities xs p=0) :
    2^xs.length = product4 (fun i => 2^(multiplicities xs (tetraProfile w.val i)).toNat) := by
  rw [← multiplicities_total xs]
  have he : 2^(sum8 (fun p => (multiplicities xs p).toNat)) =
      product8 (fun p => 2^(multiplicities xs p).toNat) := by simp only [sum8,product8,pow_add]
  rw [he]
  exact product_on_tetra w hw _ (fun p hp => by simp [hout p hp])

set_option maxRecDepth 8192 in
theorem f4_small_ratio_table : ∀ a b c d : Fin 4,
    a.val%2=1 → b.val%2=1 → c.val%2=1 → d.val%2=1 →
    2≤modeU a.val+modeU b.val+modeU c.val+modeU d.val →
    modeU a.val+modeU b.val+modeU c.val+modeU d.val≤3 →
    3*(2^a.val*2^b.val*2^c.val*2^d.val)=64*(middleCoeff a.val*middleCoeff b.val*middleCoeff c.val*middleCoeff d.val) := by decide

/-- If the all-odd tetrahedral modal mass is between 2 and 3, its exact ratio is 64/3. -/
theorem f4_small_tetra_ratio (xs : Cube) (w : Fin 256) (hw : tetraWords.contains w.val)
    (hout : ∀ p : Fin 8, bit w.val p.val=0 → multiplicities xs p=0)
    (hodd : ∀ i : Fin 4, (multiplicities xs (tetraProfile w.val i)).toNat%2=1)
    (hlo : 2≤fourModalSum (fun i => (multiplicities xs (tetraProfile w.val i)).toNat))
    (hhi : fourModalSum (fun i => (multiplicities xs (tetraProfile w.val i)).toNat)≤3) :
    3*2^xs.length=64*modalProduct xs := by
  let n : Fin 4→Nat := fun i => (multiplicities xs (tetraProfile w.val i)).toNat
  have hU (i : Fin 4) : modeU (n i)≤3 := by
    change fourModalSum n≤3 at hhi
    unfold fourModalSum at hhi
    rcases finFour i with rfl | rfl | rfl | rfl <;> omega
  have hl (i : Fin 4) : n i<4 := by
    by_contra hb
    have he := Nat.mul_le_mul (show 4≤n i by omega) (show 4≤n i by omega)
    have hh := hU i
    unfold modeU at hh
    omega
  rw [tetra_total_power xs w hw hout,tetra_modal_product xs w hw hout]
  exact f4_small_ratio_table ⟨n 0,hl 0⟩ ⟨n 1,hl 1⟩ ⟨n 2,hl 2⟩ ⟨n 3,hl 3⟩
    (hodd 0) (hodd 1) (hodd 2) (hodd 3) hlo hhi

private theorem tetra_odd_charge (xs : Cube) (w : Fin 256) (hw : tetraWords.contains w.val)
    (hf : ∀ p : Fin 8, bit w.val p.val=1 → 0<multiplicities xs p)
    (hodd : ∀ i : Fin 4, (multiplicities xs (tetraProfile w.val i)).toNat%2=1) :
    fourModalSum (fun i => (multiplicities xs (tetraProfile w.val i)).toNat)=tetraCharge xs w.val := by
  have h := tetraCharge_modeU xs w hw hf
  have h0 := hodd 0; have h1 := hodd 1; have h2 := hodd 2; have h3 := hodd 3
  dsimp only at h
  simpa [fourEvenCount,List.countP_cons,h0,h1,h2,h3] using h

private theorem f4_large_credit_margin (F H L U V : Nat) (hF : F≤16*V*H)
    (hL : 8*(H*(U*V))≤L) (hU : 4≤U) : 4*F≤3*L := by
  calc
    4*F ≤ 4*(16*V*H) := Nat.mul_le_mul_left _ hF
    _ = 64*(V*H) := by grind
    _ ≤ 96*(V*H) := Nat.mul_le_mul_right _ (by decide)
    _ = 24*(H*(4*V)) := by grind
    _ ≤ 24*(H*(U*V)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hU))
    _ = 3*(8*(H*(U*V))) := by grind
    _ ≤ 3*L := Nat.mul_le_mul_left _ hL

/-- F4 on full support without a singleton tetrahedron. All recorded hypotheses
are geometric or refer to the strict induction and the parity of the target. -/
theorem f4_odd_centre (a b : Cube)
    (ha : a≠[]) (hb : b≠[])
    (hA : oneSide 105 (a.map cubeScore)) (hB : oneSide 150 (b.map cubeScore))
    (hao : ∀ p : Fin 8, bit 105 p.val=0 → multiplicities a p=0)
    (hbo : ∀ p : Fin 8, bit 150 p.val=0 → multiplicities b p=0)
    (haf : ∀ p : Fin 8, bit 105 p.val=1 → 0<multiplicities a p)
    (hbf : ∀ p : Fin 8, bit 150 p.val=1 → 0<multiplicities b p)
    (hoa : ∀ i : Fin 4, (multiplicities a (tetraProfile 105 i)).toNat%2=1)
    (hob : ∀ i : Fin 4, (multiplicities b (tetraProfile 150 i)).toNat%2=1)
    (ho : ∀ p : Fin 8, multiplicities (a++b) p%2=1)
    (hua : 2≤fourModalSum (fun i => (multiplicities a (tetraProfile 105 i)).toNat))
    (hub : 2≤fourModalSum (fun i => (multiplicities b (tetraProfile 150 i)).toNat))
    (hsize : 6<a.length+b.length)
    (x y z : Int) (hodd : (x+y+z)%2=1) (hc : 0 < fibre (a++b) 0)
    (smaller : ∀ ns : Cube, ns.length < a.length+b.length → 0 < fibre ns 0 →
        fibre ns (doubledTarget x y z) ≤ fibre ns 0) :
    fibre (a++b) (doubledTarget x y z) ≤ fibre (a++b) 0 := by
  let U := fourModalSum (fun i => (multiplicities a (tetraProfile 105 i)).toNat)
  let V := fourModalSum (fun i => (multiplicities b (tetraProfile 150 i)).toNat)
  let H := modalProduct (a++b)
  let L := sumN crossCatalogue (occupationCredit (a++b))
  have hH : H=modalProduct a*modalProduct b := by
    apply modalProduct_disjoint_append
    intro p
    exact (oppositeSupport_zero p).elim (fun h => Or.inl (hao p h)) (fun h => Or.inr (hbo p h))
  have hP : U*V≤catalogueWorth (a++b) := by
    rw [catalogueWorth_split a b hao hbo]
    dsimp only [U,V]
    omega
  have hL : 8*(H*(U*V))≤L := le_trans
    (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left H hP)) (eight_modes_k44_weight (a++b) ho)
  have hCA : U=tetraCharge a 105 := tetra_odd_charge a ⟨105,by decide⟩ (by decide) haf hoa
  have hCB : V=tetraCharge b 150 := tetra_odd_charge b ⟨150,by decide⟩ (by decide) hbf hob
  have hFa : fibre (a++b) 0≤16*U*H := by
    have he := central_fibre_tetra_envelope a b ⟨105,by decide⟩ ⟨150,by decide⟩ (by decide) (by decide) hao hbo haf
    change fibre (a++b) 0≤(16+8*tetraCharge a 105)*(modalProduct a*modalProduct b) at he
    rw [←hH,←hCA] at he
    exact le_trans he (Nat.mul_le_mul_right _ (by change 2≤U at hua; omega))
  have hFb : fibre (a++b) 0≤16*V*H := by
    have he := central_fibre_tetra_envelope b a ⟨150,by decide⟩ ⟨105,by decide⟩ (by decide) (by decide) hbo hao hbf
    change fibre (b++a) 0≤(16+8*tetraCharge b 150)*(modalProduct b*modalProduct a) at he
    have hp : fibre (b++a) 0=fibre (a++b) 0 := by unfold fibre; rw [signed_perm (List.perm_append_comm.map cubeScore) 0]
    rw [hp,Nat.mul_comm (modalProduct b),←hH,←hCB] at he
    exact le_trans he (Nat.mul_le_mul_right _ (by change 2≤V at hub; omega))
  have hEnough : 4*fibre (a++b) 0≤3*L := by
    by_cases hUa : 4≤U
    · exact f4_large_credit_margin _ _ _ _ _ hFb hL hUa
    · by_cases hVb : 4≤V
      · rw [Nat.mul_comm U V] at hL
        exact f4_large_credit_margin _ _ _ _ _ hFa hL hVb
      · have hsmall := f4_small_tetra_ratio a ⟨105,by decide⟩ (by decide) hao hoa hua (show U≤3 by omega)
        have hcentral := fibre_append_tetra_upper a b ⟨150,by decide⟩ (by decide) hbo 0
        have hbound : 3*fibre (a++b) 0≤64*H := by
          calc
            3*fibre (a++b) 0 ≤ 3*(2^a.length*modalProduct b) := Nat.mul_le_mul_left _ hcentral
            _ = (3*2^a.length)*modalProduct b := by ac_rfl
            _ = 64*H := by rw [hsmall,hH,Nat.mul_assoc]
        have hUV : 4≤U*V := Nat.mul_le_mul hua hub
        have hL' := le_trans (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left H hUV)) hL
        have h32 : 32*H≤L := by
          have he : 8*(H*4)=32*H := by grind
          rwa [he] at hL'
        omega
  exact full_odd_from_occupation_credit a b crossCatalogue ha hb hA hB hao hbo haf hbf
    cross_catalogue_disjoint_scores cross_catalogue_allowed (cross_catalogue_mixed a b hA hB hsize)
    x y z hodd hc smaller hEnough

#print axioms lower_by_occupations
#print axioms eight_modes_k44_weight
#print axioms f4_small_tetra_ratio
#print axioms f4_odd_centre
end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section
local instance : DecidableEq Score := Classical.decEq _
local instance : DecidableEq Counts := Classical.decEq _

private theorem close_modal_coordinate (xs : Cube) (d : Counts) (p : Fin 8)
    (had : admissible (multiplicities xs) d) (h : |d p|≤multiplicities xs p%2) :
    selectedProduct xs d p=modeU (multiplicities xs p).toNat ∧
    choosePascal (multiplicities xs p).toNat (selectedAt xs d p)=
      middleCoeff (multiplicities xs p).toNat := by
  let n := (multiplicities xs p).toNat
  have hn : (n : Int)=multiplicities xs p := Int.toNat_of_nonneg (multiplicities_nonneg xs p)
  have hp := (had p).2
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have hs : selectedAt xs d p=n/2 ∨ selectedAt xs d p=n-n/2 := by
    change ((multiplicities xs p+d p)/2).toNat=n/2 ∨ ((multiplicities xs p+d p)/2).toNat=n-n/2
    omega
  change selectedAt xs d p*(n-selectedAt xs d p)=modeU n ∧
    choosePascal n (selectedAt xs d p)=middleCoeff n
  rw [modeU_middle]
  rcases hs with h | h
  · rw [h]; exact ⟨rfl,rfl⟩
  · have he : n-(n-n/2)=n/2 := by omega
    rw [h,he,Nat.mul_comm,choosePascal_symmetric n (n/2) (by omega)]
    exact ⟨rfl,rfl⟩

private theorem one_step_modal_coordinate (xs : Cube) (d : Counts) (p : Fin 8)
    (he : multiplicities xs p%2=0) (hn : 0<multiplicities xs p) (hd : |d p|=2) :
    selectedProduct xs d p+1=modeU (multiplicities xs p).toNat ∧
    middleCoeff (multiplicities xs p).toNat≤
      2*choosePascal (multiplicities xs p).toNat (selectedAt xs d p) := by
  let m := (multiplicities xs p).toNat/2
  have hb : (multiplicities xs p).toNat=2*m := by unfold m; omega
  have hm : 1≤m := by omega
  have hz : d p=2 ∨ d p= -2 := by
    by_cases h : 0≤d p
    · left; rwa [abs_of_nonneg h] at hd
    · right; rw [abs_of_neg (by omega : d p<0)] at hd; omega
  have hs : selectedAt xs d p=m-1 ∨ selectedAt xs d p=m+1 := by
    change ((multiplicities xs p+d p)/2).toNat=m-1 ∨ ((multiplicities xs p+d p)/2).toNat=m+1
    omega
  have hbin : choosePascal (2*m) (selectedAt xs d p)=choosePascal (2*m) (m-1) := by
    rcases hs with h | h
    · rw [h]
    · have hswap : m+1=2*m-(m-1) := by omega
      rw [h,hswap,choosePascal_symmetric _ _ (by omega)]
  have hprod : selectedAt xs d p*(2*m-selectedAt xs d p)=(m-1)*(m+1) := by
    rcases hs with h | h
    · rw [h,show 2*m-(m-1)=m+1 by omega]
    · rw [h,show 2*m-(m+1)=m-1 by omega,Nat.mul_comm]
  change selectedAt xs d p*((multiplicities xs p).toNat-selectedAt xs d p)+1=
    modeU (multiplicities xs p).toNat ∧ _
  rw [hb,hprod,modeU_middle,hbin]
  have hhalf : 2*m/2=m := by omega
  have hother : 2*m-m=m := by omega
  rw [hhalf,hother]
  constructor
  · have hnext : m=m-1+1 := by omega
    conv_rhs => rw [hnext]
    have hnext' : m+1=(m-1)+2 := by omega
    rw [hnext']
    grind
  · change choosePascal (2*m) (2*m/2)≤2*choosePascal (2*m) (m-1)
    rw [hhalf]
    have hratio := even_binomial_ratio m hm
    have hle := Nat.mul_le_mul_right (choosePascal (2*m) (m-1)) (show m+1≤2*m by omega)
    rw [hratio] at hle
    apply Nat.le_of_mul_le_mul_left (c := m) _ (by omega)
    calc
      m*choosePascal (2*m) m ≤ (2*m)*choosePascal (2*m) (m-1) := hle
      _ = m*(2*choosePascal (2*m) (m-1)) := by ac_rfl

private theorem product8_scale (f : Fin 8→Nat) (o : Fin 8) :
    product8 (fun p => if p=o then 2*f p else f p)=2*product8 f := by
  rcases finEight o with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [product8] <;> ac_rfl

private theorem two_side_one_step (f u : Fin 8→Nat) (o : Fin 8)
    (hf : ∀ p, p≠o → f p=u p) (ho : f o+1=u o) :
    (bit 105 o.val=1 → sideSum0 f+1=sideSum0 u ∧ sideSum1 f=sideSum1 u) ∧
    (bit 150 o.val=1 → sideSum0 f=sideSum0 u ∧ sideSum1 f+1=sideSum1 u) := by
  rcases finEight o with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · constructor
    · intro _
      constructor <;> simp only [sideSum0,sideSum1,hf 1 (by decide),hf 2 (by decide),hf 3 (by decide),hf 4 (by decide),hf 5 (by decide),hf 6 (by decide),hf 7 (by decide)] <;> rw [←ho] <;> ac_rfl
    · intro h
      exact False.elim ((by decide : bit 150 (0:Fin 8).val≠1) h)
  · constructor
    · intro h
      exact False.elim ((by decide : bit 105 (1:Fin 8).val≠1) h)
    · intro _
      constructor <;> simp only [sideSum0,sideSum1,hf 0 (by decide),hf 2 (by decide),hf 3 (by decide),hf 4 (by decide),hf 5 (by decide),hf 6 (by decide),hf 7 (by decide)] <;> rw [←ho] <;> ac_rfl
  · constructor
    · intro h
      exact False.elim ((by decide : bit 105 (2:Fin 8).val≠1) h)
    · intro _
      constructor <;> simp only [sideSum0,sideSum1,hf 0 (by decide),hf 1 (by decide),hf 3 (by decide),hf 4 (by decide),hf 5 (by decide),hf 6 (by decide),hf 7 (by decide)] <;> rw [←ho] <;> ac_rfl
  · constructor
    · intro _
      constructor <;> simp only [sideSum0,sideSum1,hf 0 (by decide),hf 1 (by decide),hf 2 (by decide),hf 4 (by decide),hf 5 (by decide),hf 6 (by decide),hf 7 (by decide)] <;> rw [←ho] <;> ac_rfl
    · intro h
      exact False.elim ((by decide : bit 150 (3:Fin 8).val≠1) h)
  · constructor
    · intro h
      exact False.elim ((by decide : bit 105 (4:Fin 8).val≠1) h)
    · intro _
      constructor <;> simp only [sideSum0,sideSum1,hf 0 (by decide),hf 1 (by decide),hf 2 (by decide),hf 3 (by decide),hf 5 (by decide),hf 6 (by decide),hf 7 (by decide)] <;> rw [←ho] <;> ac_rfl
  · constructor
    · intro _
      constructor <;> simp only [sideSum0,sideSum1,hf 0 (by decide),hf 1 (by decide),hf 2 (by decide),hf 3 (by decide),hf 4 (by decide),hf 6 (by decide),hf 7 (by decide)] <;> rw [←ho] <;> ac_rfl
    · intro h
      exact False.elim ((by decide : bit 150 (5:Fin 8).val≠1) h)
  · constructor
    · intro _
      constructor <;> simp only [sideSum0,sideSum1,hf 0 (by decide),hf 1 (by decide),hf 2 (by decide),hf 3 (by decide),hf 4 (by decide),hf 5 (by decide),hf 7 (by decide)] <;> rw [←ho] <;> ac_rfl
    · intro h
      exact False.elim ((by decide : bit 150 (6:Fin 8).val≠1) h)
  · constructor
    · intro h
      exact False.elim ((by decide : bit 105 (7:Fin 8).val≠1) h)
    · intro _
      constructor <;> simp only [sideSum0,sideSum1,hf 0 (by decide),hf 1 (by decide),hf 2 (by decide),hf 3 (by decide),hf 4 (by decide),hf 5 (by decide),hf 6 (by decide)] <;> rw [←ho] <;> ac_rfl


/-- Single near-mode contribution, for either orientation of the odd word. -/
theorem one_near_mode_k44_weight (xs : Cube) (hn : ∀ p, 0<multiplicities xs p)
    (w : Fin 256) (hw : (w.val=105 ∧ parityBits (multiplicities xs)=150) ∨
      (w.val=150 ∧ parityBits (multiplicities xs)=105)) (o : Fin 8)
    (ho : bit w.val o.val=1) (b : Bool) :
    let u := fun p => modeU (multiplicities xs p).toNat
    let P := if w.val=105 then (sideSum0 u-1)*sideSum1 u else sideSum0 u*(sideSum1 u-1)
    modalProduct xs*P ≤ 2*catalogueSummand xs (f1Deviation (parityBits (multiplicities xs)) o b) := by
  let W := parityBits (multiplicities xs)
  let d := f1Deviation W o b
  let f := selectedProduct xs d
  let u := fun p => modeU (multiplicities xs p).toNat
  have ht : tetraWords.contains W := by
    rcases hw with ⟨_,h⟩ | ⟨_,h⟩ <;> change tetraWords.contains (parityBits (multiplicities xs)) <;> rw [h] <;> decide
  have he : bit W o.val=0 := by
    rcases hw with ⟨hw,h⟩ | ⟨hw,h⟩
    · rw [hw] at ho
      change bit (parityBits (multiplicities xs)) o.val=0
      rw [h]
      rcases oppositeSupport_zero o with hh | hh
      · omega
      · exact hh
    · rw [hw] at ho
      change bit (parityBits (multiplicities xs)) o.val=0
      rw [h]
      rcases oppositeSupport_zero o with hh | hh
      · exact hh
      · omega
  obtain ⟨hada,hzero,hone,hothers⟩ := f1_near_modal_certificate _ hn ht o he b
  change admissible (multiplicities xs) d at hada
  change moment d=0 at hzero
  have he' : multiplicities xs o%2=0 := by rw [←parityBits_at,he]; rfl
  have hstep := one_step_modal_coordinate xs d o he' (hn o) hone
  have hclose (p : Fin 8) (hp : p≠o) := close_modal_coordinate xs d p hada
    ((parityBits_at (multiplicities xs) p) ▸ hothers p hp)
  have hs := two_side_one_step f u o (fun p hp => (hclose p hp).1) hstep.1
  let weights := fun p => choosePascal (multiplicities xs p).toNat (selectedAt xs d p)
  have hweight : modalProduct xs≤2*product8 weights := by
    rw [←product8_scale weights o]
    apply product8_mono
    intro p
    by_cases hp : p=o
    · subst p
      simpa only [if_pos rfl] using hstep.2
    · simpa only [if_neg hp,weights] using (Nat.le_of_eq (hclose p hp).2.symm)
  have hP : (if w.val=105 then (sideSum0 u-1)*sideSum1 u else sideSum0 u*(sideSum1 u-1)) ≤
      mixedPolynomial f := by
    unfold mixedPolynomial
    apply le_trans _ (show sideSum0 f*sideSum1 f ≤ _ by omega)
    rcases hw with ⟨hw,_⟩ | ⟨hw,_⟩
    · obtain ⟨hx,hy⟩ := hs.1 (by simpa only [hw] using ho)
      rw [if_pos hw,hy]
      exact Nat.mul_le_mul_right _ (by omega)
    · obtain ⟨hx,hy⟩ := hs.2 (by simpa only [hw] using ho)
      rw [if_neg (by omega : w.val≠105),hx]
      exact Nat.mul_le_mul_left _ (by omega)
  change modalProduct xs*_≤2*catalogueSummand xs d
  rw [catalogueSummand,if_pos hzero]
  exact (Nat.mul_le_mul hweight hP).trans_eq (Nat.mul_assoc ..)

#print axioms one_near_mode_k44_weight
end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section
local instance : DecidableEq Score := Classical.decEq _
local instance : DecidableEq Counts := Classical.decEq _

private theorem tetra_anchor_injective (w : Fin 256) (hw : w.val=105 ∨ w.val=150) :
    Function.Injective (tetraProfile w.val) := by
  change ∀ i j : Fin 4, tetraProfile w.val i=tetraProfile w.val j → i=j
  rcases hw with h | h <;> rw [h] <;> decide

private theorem scale_from_near_modes (xs : Cube) (indices : List (Fin 4×Bool)) (hnd : indices.Nodup)
    (d : Fin 4×Bool→Counts) (hinj : Function.Injective d)
    (had : ∀ i∈indices, admissible (multiplicities xs) (d i)) (k : Nat)
    (hk : ∀ i∈indices, k≤2*catalogueSummand xs (d i)) :
    indices.length*k≤2*sumN crossCatalogue (occupationCredit xs) := by
  let ds := uniqueSupport (choiceDeviations xs)
  have hs : ∀ t∈indices.map d, t∈ds := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
    exact (mem_uniqueSupport _ _).mpr ((labelled_occupation_admissible xs (d i)).mpr (had i hi))
  have hsub := sumN_subset_nodup (indices.map d) ds (catalogueSummand xs)
    (map_injective_nodup d hinj indices hnd) hs
  rw [sumN_map] at hsub
  have hh := sumN_mono indices (fun _ => k) (fun i => 2*catalogueSummand xs (d i)) hk
  rw [sumN_constant,sumN_mul_const_left] at hh
  rw [crossCatalogue_occupation_formula]
  exact le_trans hh (Nat.mul_le_mul_left 2 hsub)

/-- The near modes are distinct as labelled occupation vectors; each anchor admits both signs. -/
theorem eight_near_modes_k44_weight (xs : Cube) (hn : ∀ p, 0<multiplicities xs p)
    (w : Fin 256) (hw : (w.val=105 ∧ parityBits (multiplicities xs)=150) ∨
      (w.val=150 ∧ parityBits (multiplicities xs)=105)) :
    let u := fun p => modeU (multiplicities xs p).toNat
    let P := if w.val=105 then (sideSum0 u-1)*sideSum1 u else sideSum0 u*(sideSum1 u-1)
    4*(modalProduct xs*P)≤sumN crossCatalogue (occupationCredit xs) := by
  let U := fun p => modeU (multiplicities xs p).toNat
  let P := if w.val=105 then (sideSum0 U-1)*sideSum1 U else sideSum0 U*(sideSum1 U-1)
  let W := parityBits (multiplicities xs)
  let o := tetraProfile w.val
  let d : Fin 4×Bool→Counts := fun i=>f1Deviation W (o i.1) i.2
  let ix : List (Fin 4×Bool) :=
    [(0,false),(0,true),(1,false),(1,true),(2,false),(2,true),(3,false),(3,true)]
  have hw' : w.val=105 ∨ w.val=150 := hw.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hw'': tetraWords.contains w.val := by rcases hw' with h|h <;> rw [h] <;> decide
  have ht : tetraWords.contains W := by
    rcases hw with ⟨_,h⟩ | ⟨_,h⟩ <;> change tetraWords.contains (parityBits (multiplicities xs)) <;> rw [h] <;> decide
  have ho (i : Fin 4) : bit w.val (o i).val=1 := tetraProfile_inside w hw'' i
  have he (i : Fin 4) : bit W (o i).val=0 := by
    have hh := ho i
    change bit (parityBits (multiplicities xs)) (o i).val=0
    rcases hw with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · rw [h1] at hh; rw [h2]
      exact (oppositeSupport_zero (o i)).resolve_left (by omega)
    · rw [h1] at hh; rw [h2]
      exact (oppositeSupport_zero (o i)).resolve_right (by omega)
  have hc (i : Fin 4×Bool) := f1_near_modal_certificate _ hn ht (o i.1) (he i.1) i.2
  have hinj : Function.Injective d := by
    rintro ⟨i,b⟩ ⟨j,c⟩ hh
    by_cases hij : i=j
    · subst j
      have hh' := congrFun hh (o i)
      cases b <;> cases c <;> simp [d,f1Deviation,tetrDeviation] at hh' ⊢
    · exfalso
      have hne : o i≠o j := fun h=>hij (tetra_anchor_injective w hw' h)
      have ha := (hc (i,b)).2.2.1
      have hb := (hc (j,c)).2.2.2 (o i) hne
      change |d (i,b) (o i)|=2 at ha
      change |d (j,c) (o i)|≤(bit W (o i).val : Int) at hb
      rw [he i,←hh] at hb
      omega
  have hh := scale_from_near_modes xs ix (by decide) d hinj (fun i _ => (hc i).1) (modalProduct xs*P)
    (fun i _ => one_near_mode_k44_weight xs hn w hw (o i.1) (ho i.1) i.2)
  change 8*(modalProduct xs*P)≤2*sumN crossCatalogue (occupationCredit xs) at hh
  change 4*(modalProduct xs*P)≤_
  omega

/-- Scalar margins for F1, with the exceptional debt already paid in K43. -/
theorem f1_credit_margin (F H L UE UI : Nat) (hI : 2≤UI)
    (hL : 4*(H*((UE-1)*UI))≤L)
    (hF : F≤(16+8*(UE-4))*H ∧ F≤16*UI*H)
    (hE : UE=4 ∨ 7≤UE) : 4*F≤3*L := by
  rcases hE with he|he
  · subst UE
    have hl := Nat.mul_le_mul_left (4*H) (Nat.mul_le_mul_left 3 hI)
    have h24 : 24*H≤L := by
      calc
        24*H = 4*H*(3*2) := by grind
        _ ≤ 4*H*(3*UI) := hl
        _ = 4*(H*((4-1)*UI)) := by grind
        _ ≤ L := hL
    have hf : F≤16*H := by simpa using hF.1
    omega
  · have hstrong : 24*(H*UI)≤L := by
      calc
        24*(H*UI)=4*(H*(6*UI)) := by grind
        _ ≤ 4*(H*((UE-1)*UI)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))
        _ ≤ L := hL
    have hf : F≤16*(H*UI) := by simpa only [Nat.mul_assoc,Nat.mul_comm UI H] using hF.2
    omega

#print axioms eight_near_modes_k44_weight
#print axioms f1_credit_margin
end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

private theorem four_even_case (n : Fin 4→Nat) (hn : ∀ i, 0<n i) (hp : ∀ i, n i%2=0) :
    fourModalSum n=4 ∨ 7≤fourModalSum n := by
  have hh (i : Fin 4) : modeU (n i)=1 ∨ 4≤modeU (n i) := by
    have hpos := hn i
    have hpar := hp i
    by_cases h : n i=2
    · left; simp [h,modeU]
    · right
      have h4 : 4≤n i := by omega
      have hh := Nat.mul_le_mul h4 h4
      unfold modeU
      omega
  unfold fourModalSum
  rcases hh 0 with h0|h0 <;> rcases hh 1 with h1|h1 <;>
    rcases hh 2 with h2|h2 <;> rcases hh 3 with h3|h3 <;> omega

private theorem tetra_even_charge (xs : Cube) (w : Fin 256) (hw : tetraWords.contains w.val)
    (hf : ∀ p : Fin 8, bit w.val p.val=1 → 0<multiplicities xs p)
    (he : ∀ i : Fin 4, (multiplicities xs (tetraProfile w.val i)).toNat%2=0) :
    fourModalSum (fun i => (multiplicities xs (tetraProfile w.val i)).toNat)=tetraCharge xs w.val+4 := by
  have h := tetraCharge_modeU xs w hw hf
  have h0 := he 0; have h1 := he 1; have h2 := he 2; have h3 := he 3
  dsimp only at h
  simpa [fourEvenCount,List.countP_cons,h0,h1,h2,h3] using h

/-- F1 on full support, in either tetrahedral orientation, outside singletons. -/
theorem f1_odd_centre (a b : Cube)
    (ha : a≠[]) (hb : b≠[])
    (hA : oneSide 105 (a.map cubeScore)) (hB : oneSide 150 (b.map cubeScore))
    (hao : ∀ p : Fin 8, bit 105 p.val=0 → multiplicities a p=0)
    (hbo : ∀ p : Fin 8, bit 150 p.val=0 → multiplicities b p=0)
    (haf : ∀ p : Fin 8, bit 105 p.val=1 → 0<multiplicities a p)
    (hbf : ∀ p : Fin 8, bit 150 p.val=1 → 0<multiplicities b p)
    (hword : parityBits (multiplicities (a++b))=150 ∨ parityBits (multiplicities (a++b))=105)
    (hmore : (parityBits (multiplicities (a++b))=150 →
       2≤fourModalSum (fun i => (multiplicities b (tetraProfile 150 i)).toNat)) ∧
      (parityBits (multiplicities (a++b))=105 →
       2≤fourModalSum (fun i => (multiplicities a (tetraProfile 105 i)).toNat)))
    (hsize : 6<a.length+b.length)
    (x y z : Int) (hodd : (x+y+z)%2=1) (hc : 0 < fibre (a++b) 0)
    (smaller : ∀ ns : Cube, ns.length < a.length+b.length → 0 < fibre ns 0 →
        fibre ns (doubledTarget x y z) ≤ fibre ns 0) :
    fibre (a++b) (doubledTarget x y z) ≤ fibre (a++b) 0 := by
  let na := fun i : Fin 4 => (multiplicities a (tetraProfile 105 i)).toNat
  let nb := fun i : Fin 4 => (multiplicities b (tetraProfile 150 i)).toNat
  let A := fourModalSum na
  let B := fourModalSum nb
  let H := modalProduct (a++b)
  let L := sumN crossCatalogue (occupationCredit (a++b))
  let F := fibre (a++b) 0
  let u := fun p => modeU (multiplicities (a++b) p).toNat
  have hpa (p : Fin 8) (hp : bit 105 p.val=1) : multiplicities (a++b) p=multiplicities a p := by
    rw [multiplicities_append,Pi.add_apply,hbo p ((complementary_tetra_bits p).1 hp),add_zero]
  have hpb (p : Fin 8) (hp : bit 150 p.val=1) : multiplicities (a++b) p=multiplicities b p := by
    rw [multiplicities_append,Pi.add_apply,hao p ((complementary_tetra_bits p).2 hp),zero_add]
  have hsa : sideSum0 u=A := by
    simp only [u,sideSum0,A,fourModalSum,na,hpa 0 (by decide),hpa 3 (by decide),hpa 5 (by decide),hpa 6 (by decide)]
    rfl
  have hsb : sideSum1 u=B := by
    simp only [u,sideSum1,B,fourModalSum,nb,hpb 1 (by decide),hpb 2 (by decide),hpb 4 (by decide),hpb 7 (by decide)]
    rfl
  have hfull (p : Fin 8) : 0<multiplicities (a++b) p := by
    have hh : bit 105 p.val=1 ∨ bit 150 p.val=1 := (by decide : ∀ q : Fin 8, bit 105 q.val=1 ∨ bit 150 q.val=1) p
    rcases hh with h|h
    · rw [hpa p h]; exact haf p h
    · rw [hpb p h]; exact hbf p h
  have hi (i : Fin 4) := tetraProfile_inside ⟨105,by decide⟩ (by decide) i
  have hj (i : Fin 4) := tetraProfile_inside ⟨150,by decide⟩ (by decide) i
  have hapos (i : Fin 4) : 0<na i := by
    have hh : 0<multiplicities a (tetraProfile 105 i) := haf _ (hi i)
    unfold na
    omega
  have hbpos (i : Fin 4) : 0<nb i := by
    have hh : 0<multiplicities b (tetraProfile 150 i) := hbf _ (hj i)
    unfold nb
    omega
  have hpa' (i : Fin 4) :
      (bit (parityBits (multiplicities (a++b))) (tetraProfile 105 i).val : Int) = (na i:Int)%2 := by
    rw [parityBits_at,hpa _ (hi i)]
    unfold na
    rw [Int.toNat_of_nonneg (multiplicities_nonneg _ _)]
  have hpb' (i : Fin 4) :
      (bit (parityBits (multiplicities (a++b))) (tetraProfile 150 i).val : Int) = (nb i:Int)%2 := by
    rw [parityBits_at,hpb _ (hj i)]
    unfold nb
    rw [Int.toNat_of_nonneg (multiplicities_nonneg _ _)]
  have hH : H=modalProduct a*modalProduct b := by
    apply modalProduct_disjoint_append
    intro p
    exact (oppositeSupport_zero p).elim (fun h => Or.inl (hao p h)) (fun h => Or.inr (hbo p h))
  have hFa : F≤(16+8*tetraCharge a 105)*H := by
    rw [hH]
    exact central_fibre_tetra_envelope a b ⟨105,by decide⟩ ⟨150,by decide⟩ (by decide) (by decide) hao hbo haf
  have hFb : F≤(16+8*tetraCharge b 150)*H := by
    have he := central_fibre_tetra_envelope b a ⟨150,by decide⟩ ⟨105,by decide⟩ (by decide) (by decide) hbo hao hbf
    change fibre (b++a) 0≤(16+8*tetraCharge b 150)*(modalProduct b*modalProduct a) at he
    have hp : fibre (b++a) 0=F := by unfold F fibre; rw [signed_perm (List.perm_append_comm.map cubeScore) 0]
    rwa [hp,Nat.mul_comm (modalProduct b),←hH] at he
  have hEnough : 4*F≤3*L := by
    rcases hword with hw|hw
    · have hparA (i : Fin 4) : na i%2=0 := by
        have h := hpa' i
        rw [hw,(complementary_tetra_bits _).1 (hi i)] at h
        omega
      have hparB (i : Fin 4) : nb i%2=1 := by
        have h := hpb' i
        rw [hw,hj i] at h
        omega
      have hCa : A=tetraCharge a 105+4 := tetra_even_charge a ⟨105,by decide⟩ (by decide) haf hparA
      have hCb : B=tetraCharge b 150 := tetra_odd_charge b ⟨150,by decide⟩ (by decide) hbf hparB
      have hB2 : 2≤B := hmore.1 hw
      have hL : 4*(H*((A-1)*B))≤L := by
        have h := eight_near_modes_k44_weight (a++b) hfull ⟨105,by decide⟩ (Or.inl ⟨rfl,hw⟩)
        change 4*(H*((sideSum0 u-1)*sideSum1 u))≤L at h
        simpa only [hsa,hsb] using h
      rw [show tetraCharge a 105=A-4 by omega] at hFa
      have hFodd : F≤16*B*H := le_trans hFb (Nat.mul_le_mul_right _ (by omega))
      exact f1_credit_margin F H L A B hB2 hL ⟨hFa,hFodd⟩ (four_even_case na hapos hparA)
    · have hparA (i : Fin 4) : na i%2=1 := by
        have h := hpa' i
        rw [hw,hi i] at h
        omega
      have hparB (i : Fin 4) : nb i%2=0 := by
        have h := hpb' i
        rw [hw,(complementary_tetra_bits _).2 (hj i)] at h
        omega
      have hCa : A=tetraCharge a 105 := tetra_odd_charge a ⟨105,by decide⟩ (by decide) haf hparA
      have hCb : B=tetraCharge b 150+4 := tetra_even_charge b ⟨150,by decide⟩ (by decide) hbf hparB
      have hA2 : 2≤A := hmore.2 hw
      have hL : 4*(H*((B-1)*A))≤L := by
        have h := eight_near_modes_k44_weight (a++b) hfull ⟨150,by decide⟩ (Or.inr ⟨rfl,hw⟩)
        change 4*(H*(sideSum0 u*(sideSum1 u-1)))≤L at h
        rwa [hsa,hsb,Nat.mul_comm A] at h
      rw [show tetraCharge b 150=B-4 by omega] at hFb
      have hFodd : F≤16*A*H := le_trans hFa (Nat.mul_le_mul_right _ (by omega))
      exact f1_credit_margin F H L B A hA2 hL ⟨hFb,hFodd⟩ (four_even_case nb hbpos hparB)
  exact full_odd_from_occupation_credit a b crossCatalogue ha hb hA hB hao hbo haf hbf
    cross_catalogue_disjoint_scores cross_catalogue_allowed (cross_catalogue_mixed a b hA hB hsize)
    x y z hodd hc smaller hEnough

#print axioms f1_odd_centre
end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section
local instance : DecidableEq Score := Classical.decEq _
local instance : DecidableEq Counts := Classical.decEq _

private def spatialPhase (includeCardinality : Bool) (t : Score) : Int :=
  t 0+t 1+t 2+(if includeCardinality then t 3 else 0)

private theorem phase_add (c : Bool) (a b : Score) :
    spatialPhase c (a+b)=spatialPhase c a+spatialPhase c b := by
  cases c <;> simp [spatialPhase,Pi.add_apply] <;> omega

private theorem phase_sub (c : Bool) (a b : Score) :
    spatialPhase c (a-b)=spatialPhase c a-spatialPhase c b := by
  cases c <;> simp [spatialPhase,Pi.sub_apply] <;> omega

private theorem signed_phase_vanish (c : Bool) (xs : List Score)
    (he : ∀ a∈xs, spatialPhase c a%2=0) (t : Score)
    (ht : spatialPhase c t%4≠((xs.map (spatialPhase c)).sum)%4) :
    signed xs t=0 := by
  induction xs generalizing t with
  | nil =>
    have hn : t≠0 := by
      intro h; subst t
      apply ht
      cases c <;> rfl
    simp [signed,hn]
  | cons a xs ih =>
    have ha := he a (List.mem_cons_self ..)
    have hsub : spatialPhase c (t-a)%4≠(xs.map (spatialPhase c)).sum%4 := by
      rw [phase_sub]
      simp only [List.map_cons,List.sum_cons] at ht
      omega
    have hadd : spatialPhase c (t+a)%4≠(xs.map (spatialPhase c)).sum%4 := by
      rw [phase_add]
      simp only [List.map_cons,List.sum_cons] at ht
      omega
    have her : ∀ q∈xs, spatialPhase c q%2=0 := fun q hq=>he q (List.mem_cons_of_mem _ hq)
    simp only [signed,ih her _ hsub,ih her _ hadd,Nat.add_zero]

private theorem half_shift_bound (c : Bool) (g : Score→Nat) (u : Nat) (k : Int)
    (hu : ∀ t, g t≤u) (hz : ∀ t, spatialPhase c t%4≠k%4 → g t=0)
    (x : Score) (xs : List Score) (t : Score)
    (ho : ∀ q∈x::xs, spatialPhase c q%2=1) :
    shiftSum g (x::xs) t≤2^xs.length*u := by
  induction xs generalizing x t with
  | nil =>
    have hx := ho x (List.mem_cons_self ..)
    have hd : spatialPhase c (t-x)%4 ≠ k%4 ∨ spatialPhase c (t+x)%4 ≠ k%4 := by
      rw [phase_sub,phase_add]
      omega
    simp only [shiftSum,List.length_nil,pow_zero,one_mul]
    rcases hd with h|h
    · simpa only [hz _ h,Nat.zero_add] using hu (t+x)
    · simpa only [hz _ h,Nat.add_zero] using hu (t-x)
  | cons y ys ih =>
    have hy : ∀ q∈y::ys, spatialPhase c q%2=1 :=
      fun q hq=>ho q (List.mem_cons_of_mem _ hq)
    have h := Nat.add_le_add (ih y (t-x) hy) (ih y (t+x) hy)
    change shiftSum g (y::ys) (t-x)+shiftSum g (y::ys) (t+x)≤2^(ys.length+1)*u
    rw [pow_succ, Nat.mul_comm (2^ys.length) 2,Nat.mul_assoc,Nat.two_mul]
    exact h

private theorem f4_centre_eight_modes (xs : Cube) (ho : ∀ p : Fin 8, multiplicities xs p%2=1) :
    8*modalProduct xs≤fibre xs 0 := by
  obtain ⟨hmodes,hdist⟩ := f4_modes_certificate
  let ix : List (Fin 8) := [0,1,2,3,4,5,6,7]
  let d := f4Deviation
  let f : Counts→Nat := fun z => if moment z=0 then
    product8 (fun p => choosePascal (multiplicities xs p).toNat (selectedAt xs z p)) else 0
  have ha (i : Fin 8) : admissible (multiplicities xs) (d i) := by
    intro p
    have ⟨habs,hpar⟩ := (hmodes i).1 p
    have hp := ho p
    have hn := multiplicities_nonneg xs p
    change |f4Deviation i p|≤multiplicities xs p ∧ (f4Deviation i p)%2=multiplicities xs p%2
    exact ⟨by omega,hpar.trans hp.symm⟩
  have hinj : Function.Injective d := by
    intro i j h
    by_contra hn
    obtain ⟨p,hp⟩ := hdist i j hn
    exact hp (congrFun h p)
  have he (i : Fin 8) : f (d i)=modalProduct xs := by
    have h0 : moment (d i)=0 := funext (hmodes i).2
    have hmodal (p : Fin 8) : |d i p|≤multiplicities xs p%2 := by
      rw [(hmodes i).1 p |>.1,ho]
    unfold f
    rw [if_pos h0,← occupationCount_binomial xs _ (ha i),modal_occupation_weight xs _ (ha i) hmodal]
  let ds := uniqueSupport (choiceDeviations xs)
  have hs : ∀ t∈ix.map d, t∈ds := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
    exact (mem_uniqueSupport _ _).mpr ((labelled_occupation_admissible xs (d i)).mpr (ha i))
  have hsub := sumN_subset_nodup (ix.map d) ds f (map_injective_nodup d hinj ix (by decide)) hs
  rw [sumN_map] at hsub
  simp only [he,sumN_constant] at hsub
  rw [fibre_weighted_occupations]
  exact hsub

private theorem singleton_tetra_product (a : Cube) (h : ∀ p : Fin 8, multiplicities a p≤1) :
    modalProduct a=1 := by
  have hh (p : Fin 8) : middleCoeff (multiplicities a p).toNat=1 := by
    have hl := h p
    have h' : (multiplicities a p).toNat=0 ∨ (multiplicities a p).toNat=1 := by omega
    rcases h' with hp|hp <;> rw [hp] <;> decide
  change product8 (fun p => middleCoeff (multiplicities a p).toNat)=1
  simp [hh,product8]

/-- F-h, in either tetrahedral orientation, for every signed integer target. -/
theorem singleton_f4_centre (a b : Cube) (wa wb : Fin 256)
    (hw : (wa.val=105 ∧ wb.val=150) ∨ (wa.val=150 ∧ wb.val=105))
    (hLen : a.length=4) (hOne : ∀ p : Fin 8, multiplicities a p≤1)
    (ha : ∀ p∈a, bit wa.val p.val=1) (hb : ∀ p∈b, bit wb.val p.val=1)
    (hao : ∀ p : Fin 8, bit wa.val p.val=0 → multiplicities a p=0)
    (hbo : ∀ p : Fin 8, bit wb.val p.val=0 → multiplicities b p=0)
    (ho : ∀ p : Fin 8, multiplicities (a++b) p%2=1) (t : Score) :
    fibre (a++b) t≤fibre (a++b) 0 := by
  let c := decide (wa.val=105)
  have hwB : tetraWords.contains wb.val := by rcases hw with ⟨_,h⟩|⟨_,h⟩ <;> rw [h] <;> decide
  have hz : ∀ p : Fin 8, bit wa.val p.val=0 ∨ bit wb.val p.val=0 := by
    rcases hw with ⟨ha,hb⟩|⟨ha,hb⟩
    · rw [ha,hb]; exact oppositeSupport_zero
    · rw [ha,hb]; exact fun p=>(oppositeSupport_zero p).symm
  have hH := modalProduct_disjoint_append a b (fun p=>(hz p).elim
    (fun h=>Or.inl (hao p h)) (fun h=>Or.inr (hbo p h)))
  rw [singleton_tetra_product a hOne,Nat.one_mul] at hH
  have hcentre := f4_centre_eight_modes (a++b) ho
  rw [hH] at hcentre
  apply le_trans _ hcentre
  have hshape : (∀ p : Fin 8, bit wa.val p.val=1 → spatialPhase c (cubeScore p)%2=1) ∧
      (∀ p : Fin 8, bit wb.val p.val=1 → spatialPhase c (cubeScore p)%2=0) := by
    rcases hw with ⟨ha,hb⟩|⟨ha,hb⟩ <;>
      dsimp only [c] <;> rw [ha,hb] <;> decide
  have hPhaseA : ∀ q∈a.map cubeScore, spatialPhase c q%2=1 := by
    intro q hq; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    exact hshape.1 p (ha p hp)
  have hPhaseB : ∀ q∈b.map cubeScore, spatialPhase c q%2=0 := by
    intro q hq; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    exact hshape.2 p (hb p hp)
  have hu (v : Score) : signed (b.map cubeScore) v≤modalProduct b :=
    tetra_fibre_modal_upper b wb hwB hbo v
  have hlength : (a.map cubeScore).length=4 := by simpa using hLen
  simp only [fibre,List.map_append,signed_append_shift]
  generalize he : a.map cubeScore = s at hPhaseA hlength ⊢
  cases s with
  | nil => simp at hlength
  | cons x xs =>
    have h3 : xs.length=3 := by simpa using hlength
    have hv := half_shift_bound c (signed (b.map cubeScore)) (modalProduct b) _ hu
      (fun v hv=>signed_phase_vanish c (b.map cubeScore) hPhaseB v hv) x xs t hPhaseA
    rw [h3] at hv
    exact hv

#print axioms signed_phase_vanish
#print axioms half_shift_bound
#print axioms f4_centre_eight_modes
#print axioms singleton_f4_centre
end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

/-- Twice the coordinates of a score in the tetrahedral basis indexed by w. -/
def tetraTwiceCoord (w : Nat) (t : Score) (i : Fin 4) : Int :=
  if w=105 then
    if i=0 then 2*t 3-t 0-t 1-t 2
    else if i=1 then t 0+t 1-t 2
    else if i=2 then t 0-t 1+t 2
    else -t 0+t 1+t 2
  else
    if i=0 then t 0-t 1-t 2+t 3
    else if i=1 then -t 0+t 1-t 2+t 3
    else if i=2 then -t 0-t 1+t 2+t 3
    else t 0+t 1+t 2-t 3

theorem tetra_twice_coord_sub (w : Nat) (t u : Score) (i : Fin 4) :
    tetraTwiceCoord w (t-u) i = tetraTwiceCoord w t i-tetraTwiceCoord w u i := by
  by_cases hw : w=105 <;> rcases finFour i with rfl|rfl|rfl|rfl <;>
    norm_num [tetraTwiceCoord,hw,Pi.sub_apply] <;> omega

theorem tetra_twice_coord_moment (w : Fin 256) (hw : tetraWords.contains w.val)
    (d : Counts) (hout : ∀ p : Fin 8, bit w.val p.val=0 → d p=0) (i : Fin 4) :
    tetraTwiceCoord w.val (moment d) i=2*d (tetraProfile w.val i) := by
  rcases tetra_mask_cases w hw with h | h
  · have c1 := hout 1 (by rw [h]; decide)
    have c2 := hout 2 (by rw [h]; decide)
    have c4 := hout 4 (by rw [h]; decide)
    have c7 := hout 7 (by rw [h]; decide)
    rw [h]
    rcases finFour i with rfl|rfl|rfl|rfl
    · change 2*(d 0+d 1+d 2+d 3+d 4+d 5+d 6+d 7)-(d 1+d 3+d 5+d 7)-(d 2+d 3+d 6+d 7)-(d 4+d 5+d 6+d 7)=2*d 0
      omega
    · change (d 1+d 3+d 5+d 7)+(d 2+d 3+d 6+d 7)-(d 4+d 5+d 6+d 7)=2*d 3
      omega
    · change (d 1+d 3+d 5+d 7)-(d 2+d 3+d 6+d 7)+(d 4+d 5+d 6+d 7)=2*d 5
      omega
    · change -(d 1+d 3+d 5+d 7)+(d 2+d 3+d 6+d 7)+(d 4+d 5+d 6+d 7)=2*d 6
      omega
  · have c0 := hout 0 (by rw [h]; decide)
    have c3 := hout 3 (by rw [h]; decide)
    have c5 := hout 5 (by rw [h]; decide)
    have c6 := hout 6 (by rw [h]; decide)
    rw [h]
    rcases finFour i with rfl|rfl|rfl|rfl
    · change (d 1+d 3+d 5+d 7)-(d 2+d 3+d 6+d 7)-(d 4+d 5+d 6+d 7)+(d 0+d 1+d 2+d 3+d 4+d 5+d 6+d 7)=2*d 1
      omega
    · change -(d 1+d 3+d 5+d 7)+(d 2+d 3+d 6+d 7)-(d 4+d 5+d 6+d 7)+(d 0+d 1+d 2+d 3+d 4+d 5+d 6+d 7)=2*d 2
      omega
    · change -(d 1+d 3+d 5+d 7)-(d 2+d 3+d 6+d 7)+(d 4+d 5+d 6+d 7)+(d 0+d 1+d 2+d 3+d 4+d 5+d 6+d 7)=2*d 4
      omega
    · change (d 1+d 3+d 5+d 7)+(d 2+d 3+d 6+d 7)+(d 4+d 5+d 6+d 7)-(d 0+d 1+d 2+d 3+d 4+d 5+d 6+d 7)=2*d 7
      omega

theorem tetra_odd_target_phase (w : Fin 256) (hw : tetraWords.contains w.val)
    (x y z : Int) (h : (x+y+z)%2=1) (i : Fin 4) :
    tetraTwiceCoord w.val (doubledTarget x y z) i%4=2 := by
  rcases tetra_mask_cases w hw with hh|hh <;>
    rcases finFour i with rfl|rfl|rfl|rfl <;>
    norm_num [tetraTwiceCoord,hh,doubledTarget] <;> omega

/-- Each Boolean selects the first off-centre coefficient instead of the central one. -/
def phaseProduct (h l : Fin 4→Nat) (a b c d : Bool) : Nat :=
  (if a then l 0 else h 0)*(if b then l 1 else h 1)*
  (if c then l 2 else h 2)*(if d then l 3 else h 3)

def phaseEven (h l : Fin 4→Nat) : Nat :=
  phaseProduct h l false false false false +
  phaseProduct h l true true false false + phaseProduct h l true false true false +
  phaseProduct h l true false false true + phaseProduct h l false true true false +
  phaseProduct h l false true false true + phaseProduct h l false false true true +
  phaseProduct h l true true true true

def phaseOdd (h l : Fin 4→Nat) : Nat :=
  phaseProduct h l true false false false + phaseProduct h l false true false false +
  phaseProduct h l false false true false + phaseProduct h l false false false true +
  phaseProduct h l false true true true + phaseProduct h l true false true true +
  phaseProduct h l true true false true + phaseProduct h l true true true false

def phaseCentre (h l : Fin 4→Nat) : Nat := 2*(
  phaseProduct h l true false false false + phaseProduct h l false true false false +
  phaseProduct h l false false true false + phaseProduct h l false false false true)

/-- The difference between the two phase bounds is the product of the four gaps. -/
theorem phase_odd_le_even (h l : Fin 4→Nat) (hle : ∀ i, l i≤h i) :
    phaseOdd h l≤phaseEven h l := by
  have hh (i : Fin 4) : h i=l i+(h i-l i) := by have := hle i; omega
  generalize he : (fun i => h i-l i)=s
  have hs (i : Fin 4) : h i=l i+s i := by rw [←he]; exact hh i
  have hp : phaseEven h l=phaseOdd h l+product4 s := by
    simp only [phaseEven,phaseOdd,phaseProduct,if_true,if_false,Bool.false_eq_true,product4,hs]
    grind
  omega

private theorem phase_centre_from_zero (h l : Fin 4→Nat) (hle : ∀ i, l i≤h i)
    (ha : h 0≤2*l 0) : phaseEven h l≤phaseCentre h l := by
  let a := h 0-l 0
  let e := l 0-a
  let b := l 1
  let c := l 2
  let d := l 3
  let f := h 1-l 1
  let g := h 2-l 2
  let k := h 3-l 3
  have ha0 : h 0=2*a+e := by
    have := hle 0
    dsimp [a,e]
    omega
  have hl0 : l 0=a+e := by
    have := hle 0
    dsimp [a,e]
    omega
  have ha1 : h 1=b+f := by have := hle 1; dsimp [b,f]; omega
  have ha2 : h 2=c+g := by have := hle 2; dsimp [c,g]; omega
  have ha3 : h 3=d+k := by have := hle 3; dsimp [d,k]; omega
  let gap := a*(2*b*c*d+4*(b*c*k+b*d*g+c*d*f)+3*(b*g*k+c*f*k+d*f*g))+
    e*(2*(b*c*k+b*d*g+b*g*k+c*d*f+c*f*k+d*f*g)+f*g*k)
  have heq : phaseCentre h l = phaseEven h l+gap := by
    simp only [phaseCentre,phaseEven,phaseProduct,if_true,if_false,Bool.false_eq_true,
      ha0,hl0,ha1,ha2,ha3,gap]
    change _ = _
    have hb : l 1=b := rfl
    have hc : l 2=c := rfl
    have hd : l 3=d := rfl
    rw [hb,hc,hd]
    grind
  omega

/-- Exact, denominator-free bound for the half-integral phase of F-c. -/
theorem phase_maximum_bound (h l : Fin 4→Nat) (hle : ∀ i, l i≤h i)
    (hp : ∃ i, h i≤2*l i) :
    phaseEven h l≤phaseCentre h l ∧ phaseOdd h l≤phaseCentre h l := by
  have hphase : phaseEven h l≤phaseCentre h l := by
    obtain ⟨i,hi⟩ := hp
    rcases finFour i with rfl|rfl|rfl|rfl
    · exact phase_centre_from_zero h l hle hi
    · let f : Fin 4→Fin 4 := fun p=>if p=0 then 1 else if p=1 then 0 else p
      have hh := phase_centre_from_zero (h∘f) (l∘f) (fun p=>hle (f p)) hi
      have he : phaseEven (h∘f) (l∘f)=phaseEven h l := by
        norm_num [phaseEven,phaseProduct,f,Function.comp_def] <;> grind
      have hc : phaseCentre (h∘f) (l∘f)=phaseCentre h l := by
        norm_num [phaseCentre,phaseProduct,f,Function.comp_def] <;> grind
      rwa [he,hc] at hh
    · let f : Fin 4→Fin 4 := fun p=>if p=0 then 2 else if p=2 then 0 else p
      have hh := phase_centre_from_zero (h∘f) (l∘f) (fun p=>hle (f p)) hi
      have he : phaseEven (h∘f) (l∘f)=phaseEven h l := by
        norm_num [phaseEven,phaseProduct,f,Function.comp_def] <;> grind
      have hc : phaseCentre (h∘f) (l∘f)=phaseCentre h l := by
        norm_num [phaseCentre,phaseProduct,f,Function.comp_def] <;> grind
      rwa [he,hc] at hh
    · let f : Fin 4→Fin 4 := fun p=>if p=0 then 3 else if p=3 then 0 else p
      have hh := phase_centre_from_zero (h∘f) (l∘f) (fun p=>hle (f p)) hi
      have he : phaseEven (h∘f) (l∘f)=phaseEven h l := by
        norm_num [phaseEven,phaseProduct,f,Function.comp_def] <;> grind
      have hc : phaseCentre (h∘f) (l∘f)=phaseCentre h l := by
        norm_num [phaseCentre,phaseProduct,f,Function.comp_def] <;> grind
      rwa [he,hc] at hh
  exact ⟨hphase,le_trans (phase_odd_le_even h l hle) hphase⟩

#print axioms tetra_twice_coord_sub
#print axioms tetra_twice_coord_moment
#print axioms tetra_odd_target_phase
#print axioms phase_odd_le_even
#print axioms phase_maximum_bound

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

def evenRowWeight (m : Nat) (k : Int) : Nat :=
  if |k|≤(m : Int) then choosePascal (2*m) ((m:Int)+k).toNat else 0

def evenRowMiddle (m : Nat) : Nat := choosePascal (2*m) m

def evenRowNext (m : Nat) : Nat := if m=0 then 0 else choosePascal (2*m) (m-1)

theorem even_row_middle (m : Nat) : evenRowWeight m 0=evenRowMiddle m := by
  simp [evenRowWeight,evenRowMiddle]

theorem even_row_adjacent (m : Nat) (k : Int) (hk : |k|=1) :
    evenRowWeight m k=evenRowNext m := by
  have he : k= -1 ∨ k=1 := by
    by_cases h : k≥0
    · rw [abs_of_nonneg h] at hk; omega
    · rw [abs_of_neg (by omega : k<0)] at hk; omega
  by_cases hm : m=0
  · subst m
    simp [evenRowWeight,evenRowNext,hk]
  · have hb : (1:Int)≤m := by omega
    rw [evenRowWeight,if_pos (hk ▸ hb),evenRowNext,if_neg hm]
    rcases he with h|h
    · rw [show ((m:Int)+k).toNat=m-1 by omega]
    · rw [show ((m:Int)+k).toNat=2*m-(m-1) by omega,choosePascal_symmetric _ _ (by omega)]

theorem even_row_upper (m : Nat) (k : Int) :
    evenRowWeight m k≤evenRowMiddle m := by
  unfold evenRowWeight evenRowMiddle
  split
  · simpa only [Nat.mul_comm 2 m,Nat.mul_div_cancel _ (by decide : 0<2)] using
      (choosePascal_maximum (2*m) ((m:Int)+k).toNat)
  · exact Nat.zero_le _

theorem even_row_off_centre (m : Nat) (k : Int) (hk : k≠0) :
    evenRowWeight m k≤evenRowNext m := by
  unfold evenRowWeight evenRowNext
  split
  · rename_i h
    have hm : 1≤m := by
      obtain ⟨hl,hu⟩ := abs_le.mp h
      omega
    rw [if_neg (by omega : m≠0)]
    have hi : ((m:Int)+k).toNat≠m := by
      obtain ⟨hl,hu⟩ := abs_le.mp h
      omega
    exact even_binomial_off_centre _ _ hm hi
  · exact Nat.zero_le _

theorem even_row_next_ratios (m : Nat) :
    evenRowNext m≤evenRowMiddle m ∧ (0<m → evenRowMiddle m≤2*evenRowNext m) := by
  constructor
  · rw [←even_row_adjacent m 1 (by decide)]
    exact even_row_upper m 1
  · intro hm
    unfold evenRowMiddle evenRowNext
    rw [if_neg (by omega : m≠0)]
    have h₁ := even_binomial_ratio m hm
    have h₂ := Nat.mul_le_mul_right (choosePascal (2*m) (m-1)) (show m+1≤2*m by omega)
    rw [h₁] at h₂
    apply Nat.le_of_mul_le_mul_left (c := m) _ hm
    exact h₂.trans_eq (by ac_rfl)

/-- Four integer sign choices are indexed explicitly and counted once. -/
def sumSigns4 (f : Bool→Bool→Bool→Bool→Nat) : Nat :=
  let twice := fun g : Bool→Nat => g true+g false
  twice fun a => twice fun b => twice fun c => twice fun d => f a b c d

private theorem sumSigns4_mono (f g : Bool→Bool→Bool→Bool→Nat)
    (h : ∀ a b c d, f a b c d≤g a b c d) : sumSigns4 f≤sumSigns4 g := by
  unfold sumSigns4
  repeat' apply Nat.add_le_add
  all_goals apply h

def boolSign (b : Bool) : Int := if b then 1 else -1

def signsEven (a b c d : Bool) : Bool := !(((a ^^ b) ^^ c) ^^ d)

def rotatedSign (a b c d : Bool) (i : Fin 4) : Bool :=
  if a && b && c && d then true
  else if !a && !b && !c && !d then false
  else !(if i=0 then a else if i=1 then b else if i=2 then c else d)

def singletonOpposite (w : Nat) (i : Fin 4) : Fin 8 := ⟨7-(tetraProfile w i).val,by omega⟩

def singletonQuartet (w : Nat) : Cube :=
  [singletonOpposite w 0,singletonOpposite w 1,singletonOpposite w 2,singletonOpposite w 3]

def singletonScore (w : Nat) (a b c d : Bool) : Score :=
  let s := fun i b => if b then cubeScore (singletonOpposite w i) else -cubeScore (singletonOpposite w i)
  s 0 a+s 1 b+s 2 c+s 3 d

set_option maxRecDepth 8192 in
theorem singleton_phase_table :
    ∀ v a b c d : Bool, ∀ i : Fin 4,
      let w := if v then 105 else 150
      tetraTwiceCoord w (singletonScore w a b c d) i =
        boolSign a+boolSign b+boolSign c+boolSign d-
        2*boolSign (if i=0 then a else if i=1 then b else if i=2 then c else d) := by decide

theorem singleton_phase_coordinates (w : Fin 256) (hw : tetraWords.contains w.val)
    (a b c d : Bool) (i : Fin 4) :
    if signsEven a b c d then
      tetraTwiceCoord w.val (singletonScore w.val a b c d) i=2*boolSign (rotatedSign a b c d i)
    else tetraTwiceCoord w.val (singletonScore w.val a b c d) i%4=0 := by
  have hh : ∀ a b c d : Bool, ∀ i : Fin 4,
      let q := boolSign a+boolSign b+boolSign c+boolSign d-
          2*boolSign (if i=0 then a else if i=1 then b else if i=2 then c else d)
      if signsEven a b c d then q=2*boolSign (rotatedSign a b c d i) else q%4=0 := by decide
  rcases tetra_mask_cases w hw with h|h
  · rw [h,show tetraTwiceCoord 105 (singletonScore 105 a b c d) i=_ from singleton_phase_table true a b c d i]
    exact hh a b c d i
  · rw [h,show tetraTwiceCoord 150 (singletonScore 150 a b c d) i=_ from singleton_phase_table false a b c d i]
    exact hh a b c d i

/-- Summing over signs of the singleton tetrahedron is its labelled convolution. -/
theorem singleton_quartet_convolution (w : Nat) (xs : Cube) (t : Score) :
    fibre (singletonQuartet w++xs) t =
      sumSigns4 (fun a b c d=>fibre xs (t-singletonScore w a b c d)) := by
  simp only [fibre,List.map_append,singletonQuartet,List.map_cons,List.map_nil,
    signed_append_shift,shiftSum,sumSigns4,singletonScore]
  simp only [Bool.false_eq_true,if_false,if_true,sub_add_eq_sub_sub,sub_neg_eq_add]

/-- After changing the preferred sign coordinatewise, there are still only two phases. -/
theorem singleton_phase_majorant (h l : Fin 4→Nat) (u v w z : Bool) :
    sumSigns4 (fun a b c d => if signsEven a b c d then
      phaseProduct h l (rotatedSign a b c d 0 ^^ u) (rotatedSign a b c d 1 ^^ v)
        (rotatedSign a b c d 2 ^^ w) (rotatedSign a b c d 3 ^^ z) else 0) =
      if signsEven u v w z then phaseEven h l else phaseOdd h l := by
  cases u <;> cases v <;> cases w <;> cases z <;>
    simp [sumSigns4,signsEven,rotatedSign,phaseEven,phaseOdd,phaseProduct] <;> ac_rfl

#print axioms even_row_middle
#print axioms even_row_adjacent
#print axioms even_row_upper
#print axioms even_row_off_centre
#print axioms even_row_next_ratios
#print axioms singleton_phase_table
#print axioms singleton_phase_coordinates
#print axioms singleton_quartet_convolution
#print axioms singleton_phase_majorant

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

private theorem tetra_coord_complete (w : Fin 256) (hw : tetraWords.contains w.val) (p : Fin 8) :
    bit w.val p.val=1 → ∃ i : Fin 4, tetraProfile w.val i=p := by
  rcases tetra_mask_cases w hw with h|h
  · rw [h]; exact (by decide : ∀ p : Fin 8, bit 105 p.val=1 → ∃ i : Fin 4, tetraProfile 105 i=p) p
  · rw [h]; exact (by decide : ∀ p : Fin 8, bit 150 p.val=1 → ∃ i : Fin 4, tetraProfile 150 i=p) p

private theorem tetra_coord_distinct (w : Fin 256) (hw : tetraWords.contains w.val) :
    ∀ i j : Fin 4, tetraProfile w.val i=tetraProfile w.val j → i=j := by
  rcases tetra_mask_cases w hw with h|h <;> rw [h] <;> decide

private def tetraLift (w : Nat) (k : Fin 4→Int) (p : Fin 8) : Int :=
  if p=tetraProfile w 0 then k 0
  else if p=tetraProfile w 1 then k 1
  else if p=tetraProfile w 2 then k 2
  else if p=tetraProfile w 3 then k 3
  else 0

private theorem tetraLift_inside (w : Fin 256) (hw : tetraWords.contains w.val)
    (k : Fin 4→Int) (i : Fin 4) : tetraLift w.val k (tetraProfile w.val i)=k i := by
  have hh (j : Fin 4) : (tetraProfile w.val i=tetraProfile w.val j) ↔ i=j :=
    ⟨tetra_coord_distinct w hw i j,fun h => congrArg (tetraProfile w.val) h⟩
  simp only [tetraLift,hh]
  rcases finFour i with rfl|rfl|rfl|rfl <;> rfl

private theorem tetraLift_off (w : Fin 256) (hw : tetraWords.contains w.val)
    (k : Fin 4→Int) (p : Fin 8) (hp : bit w.val p.val=0) : tetraLift w.val k p=0 := by
  have hh (j : Fin 4) : p≠tetraProfile w.val j := by
    intro he
    rw [he,tetraProfile_inside w hw j] at hp
    omega
  simp [tetraLift,hh]

private theorem tetra_coord_injective (w : Fin 256) (hw : tetraWords.contains w.val)
    (a b : Score) (h : ∀ i, tetraTwiceCoord w.val a i=tetraTwiceCoord w.val b i) : a=b := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  rcases tetra_mask_cases w hw with hh | hh <;>
    norm_num [tetraTwiceCoord,hh] at h0 h1 h2 h3 <;>
    funext j <;> rcases finFour j with rfl|rfl|rfl|rfl <;> omega

theorem tetra_even_phase_vanish (xs : Cube) (w : Fin 256) (hw : tetraWords.contains w.val)
    (m : Fin 4→Nat) (hn : ∀ i, multiplicities xs (tetraProfile w.val i)=2*(m i:Int))
    (hout : ∀ p : Fin 8, bit w.val p.val=0 → multiplicities xs p=0)
    (t : Score) (i : Fin 4) (hphase : tetraTwiceCoord w.val t i%4 ≠ 0) : fibre xs t=0 := by
  by_contra hb
  obtain ⟨d,hd,hm⟩ := (signed_positive_iff xs t).mp (show 0<fibre xs t by omega)
  rw [←hm,tetra_twice_coord_moment w hw d (fun p h=>admissible_off_support _ _ hd p (hout p h))] at hphase
  have hp := (hd (tetraProfile w.val i)).2
  rw [hn i] at hp
  omega

/-- On the phase divisible by four, the fibre is the product of ordinary row weights. -/
theorem tetra_even_row_product (xs : Cube) (w : Fin 256) (hw : tetraWords.contains w.val)
    (m : Fin 4→Nat) (hn : ∀ i, multiplicities xs (tetraProfile w.val i)=2*(m i:Int))
    (hout : ∀ p : Fin 8, bit w.val p.val=0 → multiplicities xs p=0)
    (t : Score) (hphase : ∀ i, tetraTwiceCoord w.val t i%4=0) :
    fibre xs t=product4 (fun i=>evenRowWeight (m i) (tetraTwiceCoord w.val t i/4)) := by
  let k := fun i => tetraTwiceCoord w.val t i/4
  let v := fun i => evenRowWeight (m i) (k i)
  have he (d : Counts) (had : admissible (multiplicities xs) d) (hs : moment d=t) :
      fibre xs t=product4 v := by
    have hzero (p : Fin 8) (hp : bit w.val p.val=0) := admissible_off_support _ _ had p (hout p hp)
    rw [←hs,tetra_fibre_weight xs w hw hout d had]
    apply (product_on_tetra w hw _ (fun p hp=> by
      simp [selectedAt,hout p hp,hzero p hp,choosePascal_zero])).trans
    congr 1
    funext i
    have hd := tetra_twice_coord_moment w hw d hzero i
    rw [hs] at hd
    have hmod := hphase i
    have hdi : d (tetraProfile w.val i)=2*k i := by dsimp [k]; omega
    have hab := (had (tetraProfile w.val i)).1
    rw [hdi,hn i] at hab
    obtain ⟨hl,hu⟩ := abs_le.mp hab
    have hh : |k i|≤(m i:Int) := abs_le.mpr ⟨by omega,by omega⟩
    have hen : (multiplicities xs (tetraProfile w.val i)).toNat=2*m i := by rw [hn i]; omega
    have hes : selectedAt xs d (tetraProfile w.val i)=((m i:Int)+k i).toNat := by
      unfold selectedAt
      rw [hn i,hdi]
      congr 1
      omega
    simp [v,evenRowWeight,hh,hen,hes]
  by_cases hh : ∀ i, |k i|≤(m i:Int)
  · let d := tetraLift w.val (fun i=>2*k i)
    have hdo (p : Fin 8) (hp : bit w.val p.val=0) : d p=0 := tetraLift_off w hw _ p hp
    have hdi (i : Fin 4) : d (tetraProfile w.val i)=2*k i := tetraLift_inside w hw _ i
    have ha : admissible (multiplicities xs) d := by
      intro p
      rcases bits_range w.val p.val with hb|hb
      · simp [hdo p hb,hout p hb]
      · obtain ⟨i,rfl⟩ := tetra_coord_complete w hw p hb
        obtain ⟨hl,hu⟩ := abs_le.mp (hh i)
        rw [hdi,hn]
        exact ⟨abs_le.mpr ⟨by omega,by omega⟩,by omega⟩
    have ht : moment d=t := by
      apply tetra_coord_injective w hw
      intro i
      rw [tetra_twice_coord_moment w hw d hdo i,hdi]
      have hp := hphase i
      dsimp [k]
      omega
    exact he d ha ht
  · have hprod : product4 v=0 := by
      push_neg at hh
      obtain ⟨i,hi⟩ := hh
      have hv : v i=0 := if_neg (by omega)
      rcases finFour i with rfl|rfl|rfl|rfl <;> simp [product4,hv]
    rw [hprod]
    by_contra hb
    obtain ⟨d,hd,hs⟩ := (signed_positive_iff xs t).mp (show 0<fibre xs t by omega)
    exact hb ((he d hd hs).trans hprod)

#print axioms tetra_even_phase_vanish
#print axioms tetra_even_row_product

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

private def signCoordinate (a b c d : Bool) (i : Fin 4) : Int :=
  boolSign a+boolSign b+boolSign c+boolSign d-
    2*boolSign (if i=0 then a else if i=1 then b else if i=2 then c else d)

private theorem signcoord_0 (a b c d : Bool) :
    signCoordinate a b c d 0=boolSign a+boolSign b+boolSign c+boolSign d-2*boolSign a := rfl

private theorem signcoord_1 (a b c d : Bool) :
    signCoordinate a b c d 1=boolSign a+boolSign b+boolSign c+boolSign d-2*boolSign b := rfl

private theorem signcoord_2 (a b c d : Bool) :
    signCoordinate a b c d 2=boolSign a+boolSign b+boolSign c+boolSign d-2*boolSign c := rfl

private theorem signcoord_3 (a b c d : Bool) :
    signCoordinate a b c d 3=boolSign a+boolSign b+boolSign c+boolSign d-2*boolSign d := rfl


private theorem signcoord_formula (w : Fin 256) (hw : tetraWords.contains w.val)
    (a b c d : Bool) (i : Fin 4) :
    tetraTwiceCoord w.val (singletonScore w.val a b c d) i=signCoordinate a b c d i := by
  rcases tetra_mask_cases w hw with h|h
  · rw [h]; exact singleton_phase_table true a b c d i
  · rw [h]; exact singleton_phase_table false a b c d i

theorem tetra_twice_coord_zero (w : Nat) (i : Fin 4) : tetraTwiceCoord w 0 i=0 := by
  simp [tetraTwiceCoord,Pi.zero_apply]

set_option maxRecDepth 8192 in
/-- At the centre, the eight surviving terms are the four first axial coefficients twice. -/
theorem singleton_phase_centre (xs : Cube) (w : Fin 256) (hw : tetraWords.contains w.val)
    (m : Fin 4→Nat) (hn : ∀ i, multiplicities xs (tetraProfile w.val i)=2*(m i:Int))
    (hout : ∀ p : Fin 8, bit w.val p.val=0 → multiplicities xs p=0) :
    fibre (singletonQuartet w.val++xs) 0 =
      phaseCentre (fun i=>evenRowMiddle (m i)) (fun i=>evenRowNext (m i)) := by
  rw [singleton_quartet_convolution]
  let g := fun a b c d => if signsEven a b c d then 0
    else product4 (fun i=>evenRowWeight (m i) (-signCoordinate a b c d i/4))
  have hg (a b c d : Bool) : fibre xs (0-singletonScore w.val a b c d)=g a b c d := by
    have hc (i : Fin 4) :
        tetraTwiceCoord w.val (0-singletonScore w.val a b c d) i = -signCoordinate a b c d i := by
      rw [tetra_twice_coord_sub,tetra_twice_coord_zero,signcoord_formula w hw,zero_sub]
    by_cases h : signsEven a b c d
    · have hp := singleton_phase_coordinates w hw a b c d 0
      rw [if_pos h] at hp
      have hh := signcoord_formula w hw a b c d 0
      have hbad : tetraTwiceCoord w.val (0-singletonScore w.val a b c d) 0%4≠0 := by
        rw [hc,←hh,hp]
        cases rotatedSign a b c d 0 <;> decide
      simpa only [g,if_pos h] using tetra_even_phase_vanish xs w hw m hn hout _ 0 hbad
    · have hphase (i : Fin 4) : tetraTwiceCoord w.val (0-singletonScore w.val a b c d) i%4=0 := by
        have hp := singleton_phase_coordinates w hw a b c d i
        rw [if_neg h,signcoord_formula w hw] at hp
        rw [hc]
        omega
      rw [tetra_even_row_product xs w hw m hn hout _ hphase]
      simp only [g,if_neg h,hc]
  simp only [hg]
  unfold g
  norm_num [sumSigns4,signsEven,signcoord_0,signcoord_1,signcoord_2,signcoord_3,boolSign,product4,phaseCentre,
    phaseProduct,even_row_middle,even_row_adjacent _ 1 (by decide),even_row_adjacent _ (-1) (by decide),Nat.two_mul]
  <;> ac_rfl

private theorem phase_off_nearest (t : Int) (s : Bool) (h : t%4=2) :
    (t-2*boolSign s)%4=0 ∧
      (s ^^ decide (0≤t))=true → ((t-2*boolSign s)/4)≠0 := by
  intro hp
  rcases hp with ⟨_,hs⟩
  cases s <;> by_cases ht : 0≤t <;> simp [boolSign,ht] at hs ⊢ <;> omega

private theorem phase_coord_compatible (t : Int) (s : Bool) (h : t%4=2) :
    (t-2*boolSign s)%4=0 := by
  cases s <;> simp [boolSign] <;> omega

/-- F-c for the odd phase required in the general half-cardinality argument. -/
theorem singleton_fc_odd_centre (xs : Cube) (w : Fin 256) (hw : tetraWords.contains w.val)
    (m : Fin 4→Nat) (hn : ∀ i, multiplicities xs (tetraProfile w.val i)=2*(m i:Int))
    (hout : ∀ p : Fin 8, bit w.val p.val=0 → multiplicities xs p=0)
    (x y z : Int) (hodd : (x+y+z)%2=1)
    (hc : 0<fibre (singletonQuartet w.val++xs) 0) :
    fibre (singletonQuartet w.val++xs) (doubledTarget x y z)≤fibre (singletonQuartet w.val++xs) 0 := by
  let t := doubledTarget x y z
  let h := fun i=>evenRowMiddle (m i)
  let l := fun i=>evenRowNext (m i)
  let fav := fun i=>decide (0≤tetraTwiceCoord w.val t i)
  rw [singleton_phase_centre xs w hw m hn hout] at hc ⊢
  have hp : ∃ i, 0<m i := by
    by_contra hb
    have hm (i : Fin 4) : m i=0 := by
      have hh : ¬ 0<m i := fun hi=>hb ⟨i,hi⟩
      omega
    simpa [phaseCentre,phaseProduct,evenRowNext,hm] using hc
  have hmaj := phase_maximum_bound h l (fun i=>(even_row_next_ratios (m i)).1)
    (by obtain ⟨i,hi⟩ := hp; exact ⟨i,(even_row_next_ratios (m i)).2 hi⟩)
  let bound := fun a b c d => if signsEven a b c d then
    phaseProduct h l (rotatedSign a b c d 0 ^^ fav 0) (rotatedSign a b c d 1 ^^ fav 1)
      (rotatedSign a b c d 2 ^^ fav 2) (rotatedSign a b c d 3 ^^ fav 3) else 0
  have hbound (a b c d : Bool) : fibre xs (t-singletonScore w.val a b c d)≤bound a b c d := by
    have ht (i : Fin 4) : tetraTwiceCoord w.val t i%4=2 := tetra_odd_target_phase w hw x y z hodd i
    by_cases he : signsEven a b c d
    · have hc (i : Fin 4) :
          tetraTwiceCoord w.val (t-singletonScore w.val a b c d) i =
            tetraTwiceCoord w.val t i-2*boolSign (rotatedSign a b c d i) := by
        have hh := singleton_phase_coordinates w hw a b c d i
        rw [if_pos he] at hh
        rw [tetra_twice_coord_sub,hh]
      have hphase (i : Fin 4) : tetraTwiceCoord w.val (t-singletonScore w.val a b c d) i%4=0 := by
        rw [hc]
        exact phase_coord_compatible _ _ (ht i)
      have hr (i : Fin 4) :
          evenRowWeight (m i) (tetraTwiceCoord w.val (t-singletonScore w.val a b c d) i/4) ≤
          if rotatedSign a b c d i ^^ fav i then l i else h i := by
        by_cases hb : (rotatedSign a b c d i ^^ fav i)=true
        · rw [if_pos hb,hc]
          exact even_row_off_centre _ _ (phase_off_nearest _ _ (ht i) ⟨by simpa only [hc] using hphase i,hb⟩)
        · rw [if_neg hb]
          exact even_row_upper _ _
      rw [tetra_even_row_product xs w hw m hn hout _ hphase]
      simp only [bound,if_pos he,phaseProduct,product4]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hr 0) (hr 1)) (hr 2)) (hr 3)
    · have hh := singleton_phase_coordinates w hw a b c d 0
      rw [if_neg he] at hh
      have hbad : tetraTwiceCoord w.val (t-singletonScore w.val a b c d) 0%4≠0 := by
        rw [tetra_twice_coord_sub]
        have := ht 0
        omega
      rw [tetra_even_phase_vanish xs w hw m hn hout _ 0 hbad]
      exact Nat.zero_le _
  rw [singleton_quartet_convolution]
  apply le_trans (sumSigns4_mono _ _ hbound)
  change sumSigns4 (fun a b c d => if signsEven a b c d then
    phaseProduct h l (rotatedSign a b c d 0 ^^ fav 0) (rotatedSign a b c d 1 ^^ fav 1)
      (rotatedSign a b c d 2 ^^ fav 2) (rotatedSign a b c d 3 ^^ fav 3) else 0) ≤ _
  rw [singleton_phase_majorant]
  split
  · exact hmaj.1
  · exact hmaj.2

#print axioms singleton_phase_centre
#print axioms singleton_fc_odd_centre

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

def maskSubset (a b : Nat) : Bool :=
  (List.range 8).all fun p=>decide (bit a p≤bit b p)

def supportCount (s : Nat) : Nat := (List.range 8).countP fun p=>decide (bit s p=1)

def sideCount (s w : Nat) : Nat :=
  (List.range 8).countP fun p=>decide (bit s p=1 ∧ bit w p=1)

/-- The five nonempty support cases of the independent CF028 audit. -/
def auditedCF3Cases (s w : Nat) : List Bool :=
  [decide (s=255 ∧ w≠0),
   decide (w=0),
   decide (supportCount s≤5 ∧ w≠0),
   tetraWords.contains w && decide (5<supportCount s ∧ supportCount s<8),
   !(tetraWords.contains w) && decide (w≠0 ∧ 5<supportCount s ∧ supportCount s<8) &&
     decide (sideCount s 105=2 ∨ sideCount s 105=3 ∨ sideCount s 150=2 ∨ sideCount s 150=3)]

def auditedCF3Pairs : List (Nat×Nat) :=
  parityWords.flatMap fun w=>
    ((List.range 256).filter fun s=>decide (s≠0) && maskSubset w s).map fun s=>(s,w)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cf3_audit_partition_certificate :
    auditedCF3Pairs.length=480 ∧
    auditedCF3Pairs.all (fun (s,w)=>(auditedCF3Cases s w).countP id == 1)=true ∧
    ([0,1,2,3,4].map fun i=>auditedCF3Pairs.countP (fun (s,w)=>(auditedCF3Cases s w)[i]?.getD false))=
      [15,255,70,20,120] := by decide

/-- The excluded empty support corresponds to a unit mass at score zero. -/
theorem cf3_empty_centre (t : Score) : fibre [] t≤fibre [] 0 := by
  classical
  by_cases h : t=0
  · rw [h]
  · simp [fibre,signed,h]

#print axioms cf3_audit_partition_certificate
#print axioms cf3_empty_centre

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

private theorem singleton_quartet_counts (w : Fin 256) (hw : tetraWords.contains w.val) (p : Fin 8) :
    multiplicities (singletonQuartet w.val) p=1-(bit w.val p.val:Int) := by
  rcases tetra_mask_cases w hw with h|h
  · rw [h]; exact (by decide : ∀ p : Fin 8, multiplicities (singletonQuartet 105) p=1-(bit 105 p.val:Int)) p
  · rw [h]; exact (by decide : ∀ p : Fin 8, multiplicities (singletonQuartet 150) p=1-(bit 150 p.val:Int)) p

/-- F-c with either orientation of the even tetrahedron, including zero even multiplicities.
The target can be any integer score with half-cardinality. -/
theorem singleton_fc_centre (a xs : Cube) (w : Fin 256) (hw : tetraWords.contains w.val)
    (hs : ∀ p, multiplicities a p=1-(bit w.val p.val:Int))
    (he : ∀ p, multiplicities xs p%2=0)
    (hout : ∀ p : Fin 8, bit w.val p.val=0 → multiplicities xs p=0)
    (t : Score) (ht : t 3=0) (hc : 0 < fibre (a++xs) 0) :
    fibre (a++xs) t≤fibre (a++xs) 0 := by
  have hp : a.Perm (singletonQuartet w.val) := by
    apply List.perm_iff_count.mpr
    intro p
    have hh := (multiplicities_count a p).trans ((hs p).trans (singleton_quartet_counts w hw p).symm)
    rw [←multiplicities_count] at hh
    exact Int.ofNat_inj.mp hh
  have hperm (t : Score) : fibre (a++xs) t=fibre (singletonQuartet w.val++xs) t :=
    signed_perm ((hp.append_right xs).map cubeScore) t
  simp only [hperm] at hc ⊢
  by_cases hv : 0 < fibre (singletonQuartet w.val++xs) t
  · have hh := half_cardinality_target (singletonQuartet w.val++xs) t hc hv ht
    let x := t 0/2
    let y := t 1/2
    let z := t 2/2
    change t=doubledTarget x y z at hh
    rw [hh]
    by_cases h0 : x=0 ∧ y=0 ∧ z=0
    · obtain ⟨hx,hy,hz⟩ := h0
      have hzero : doubledTarget x y z=0 := by
        rw [hx,hy,hz]
        funext j
        rcases finFour j with rfl|rfl|rfl|rfl <;> rfl
      rw [hzero]
    by_cases parity : (x+y+z)%2=0
    · exact Nat.le_of_lt (strict_even_cube _ x y z (by omega) parity hc)
    · let m := fun i=>((multiplicities xs (tetraProfile w.val i))/2).toNat
      have hn (i : Fin 4) : multiplicities xs (tetraProfile w.val i)=2*(m i:Int) := by
        have hpar := he (tetraProfile w.val i)
        have hpos := multiplicities_nonneg xs (tetraProfile w.val i)
        dsimp [m]
        omega
      exact singleton_fc_odd_centre xs w hw m hn hout x y z (by omega) hc
  · omega

/-- When the supported profiles are affinely independent, accessibility forces even multiplicities. -/
theorem independent_support_centre (xs : Cube)
    (hinj : ∀ d : Counts, (∀ p, multiplicities xs p=0 → d p=0) → moment d=0 → d=0)
    (t : Score) (hc : 0<fibre xs 0) : fibre xs t≤fibre xs 0 := by
  obtain ⟨d,hd,hm⟩ := (signed_positive_iff xs 0).mp hc
  have hzero := hinj d (fun p hp=>admissible_off_support _ _ hd p hp) hm
  subst d
  apply even_multiplicities_centre
  intro p
  simpa only [Pi.zero_apply,Int.zero_emod] using (hd p).2.symm

#print axioms singleton_fc_centre
#print axioms independent_support_centre

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

def cfSupportMask (n : Counts) : Nat := parityBits (fun p=>if 0<n p then 1 else 0)

theorem cf_support_mask_at (n : Counts) (p : Fin 8) :
    (bit (cfSupportMask n) p.val:Int)=if 0<n p then 1 else 0 := by
  rw [cfSupportMask,parityBits_at]
  by_cases h : 0<n p <;> simp [h]

private theorem cf_support_contains_odd (xs : Cube) :
    maskSubset (parityBits (multiplicities xs)) (cfSupportMask (multiplicities xs))=true := by
  simp only [maskSubset,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  intro j hj
  let p : Fin 8 := ⟨j,hj⟩
  have hh := parityBits_at (multiplicities xs) p
  have hs := cf_support_mask_at (multiplicities xs) p
  have hn := multiplicities_nonneg xs p
  change bit (parityBits (multiplicities xs)) p.val≤bit (cfSupportMask (multiplicities xs)) p.val
  by_cases hp : 0<multiplicities xs p
  · rw [if_pos hp] at hs
    omega
  · rw [if_neg hp] at hs
    omega

/-- Binds the finite audit to the parity word of an actual accessible configuration. -/
theorem cf_real_input_audit (xs : Cube) (hxs : xs≠[]) (hc : 0<fibre xs 0) :
    let s := cfSupportMask (multiplicities xs)
    let w := parityBits (multiplicities xs)
    (s,w)∈auditedCF3Pairs ∧ (auditedCF3Cases s w).countP id=1 := by
  let n := multiplicities xs
  let s := cfSupportMask n
  let w := parityBits n
  have hs : s<256 := parityBits_lt _
  have hwn : w<256 := parityBits_lt _
  have hsn : s≠0 := by
    intro hz
    cases xs with
    | nil => exact hxs rfl
    | cons p tail =>
      have h := cf_support_mask_at n p
      change (bit s p.val:Int)=_ at h
      rw [hz] at h
      have hh : 0<n p := by
        have hn := multiplicities_nonneg tail p
        change 0<multiplicities (p::tail) p
        simp [multiplicities,Pi.add_apply,unitProfile]
        omega
      rw [if_pos hh] at h
      simp [bit] at h
  obtain ⟨d,hd,hm⟩ := (signed_positive_iff xs 0).mp hc
  have hpar (j : Fin 4) : moment n j%2=0 := by
    have hh := moments_mod_two n d hd j
    rw [congrFun hm j,Pi.zero_apply] at hh
    omega
  have hword : w∈parityWords := by
    have h := parityBits_even n hpar
    change evenWord w=true at h
    rw [parity_word_classification ⟨w,hwn⟩] at h
    exact List.contains_iff_mem.mp h
  have hmem : (s,w)∈auditedCF3Pairs := by
    apply List.mem_flatMap.mpr
    refine ⟨w,hword,List.mem_map.mpr ⟨s,?_,rfl⟩⟩
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hs,(Bool.and_eq_true _ _).mpr
      ⟨decide_eq_true hsn,cf_support_contains_odd xs⟩⟩
  have hh := List.all_eq_true.mp cf3_audit_partition_certificate.2.1 (s,w) hmem
  exact ⟨hmem,beq_iff_eq.mp hh⟩

#print axioms cf_support_mask_at
#print axioms cf_real_input_audit

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

private theorem complementary_tetra_word (p : Fin 8) :
    bit 105 p.val+bit 150 p.val=1 := (by decide : ∀ q : Fin 8, bit 105 q.val+bit 150 q.val=1) p

theorem filter_multiplicities (xs : Cube) (f : Fin 8→Bool) (p : Fin 8) :
    multiplicities (xs.filter f) p=if f p then multiplicities xs p else 0 := by
  induction xs with
  | nil => simp [multiplicities]
  | cons q qs ih =>
    by_cases h : q=p
    · subst q
      cases hf : f p <;> simp [hf,multiplicities,Pi.add_apply,unitProfile,ih]
    · have hne : p≠q := Ne.symm h
      cases hq : f q <;> cases hp : f p <;>
        simp [hq,hp,multiplicities,Pi.add_apply,unitProfile,hne,ih]

private theorem tetra_split (xs : Cube) :
    ∃ a b : Cube, (a++b).Perm xs ∧
      (∀ p∈a, bit 105 p.val=1) ∧ (∀ p∈b, bit 150 p.val=1) ∧
      (∀ p, multiplicities a p=if bit 105 p.val=1 then multiplicities xs p else 0) ∧
      (∀ p, multiplicities b p=if bit 150 p.val=1 then multiplicities xs p else 0) := by
  let f : Fin 8→Bool := fun p=>decide (bit 105 p.val=1)
  let a := xs.filter f
  let b := xs.filter (!f ·)
  refine ⟨a,b,List.filter_append_perm f xs,?_,?_,?_,?_⟩
  · intro p hp
    exact of_decide_eq_true (List.mem_filter.mp hp).2
  · intro p hp
    have hh := (List.mem_filter.mp hp).2
    have hw := complementary_tetra_word p
    have h : bit 105 p.val≠1 := by simpa [f] using hh
    omega
  · intro p
    simpa [a,f] using filter_multiplicities xs f p
  · intro p
    have hh := filter_multiplicities xs (!f ·) p
    have hw := complementary_tetra_word p
    have he : ¬bit 105 p.val=1 ↔ bit 150 p.val=1 := by omega
    simpa [b,f,he] using hh

private theorem odd_tetra_singletons_or_mass (a : Cube) (w : Fin 256) (hw : tetraWords.contains w.val)
    (hout : ∀ p : Fin 8, bit w.val p.val=0 → multiplicities a p=0)
    (hf : ∀ i : Fin 4, (multiplicities a (tetraProfile w.val i)).toNat%2=1) :
    (∀ p : Fin 8, multiplicities a p=(bit w.val p.val:Int)) ∨
      2≤fourModalSum (fun i => (multiplicities a (tetraProfile w.val i)).toNat) := by
  let n := fun i=> (multiplicities a (tetraProfile w.val i)).toNat
  by_cases hh : ∃ i : Fin 4, 3≤n i
  · obtain ⟨i,hi⟩ := hh
    have hmul := Nat.mul_le_mul hi hi
    have hU : 2≤modeU (n i) := by unfold modeU; omega
    right
    change 2≤fourModalSum n
    unfold fourModalSum
    rcases finFour i with rfl|rfl|rfl|rfl <;> omega
  · left
    intro p
    rcases bits_range w.val p.val with hz|ho
    · rw [hout p hz,hz]; rfl
    · obtain ⟨i,rfl⟩ := tetra_coord_complete w hw p ho
      have hi := hf i
      have hli : ¬ 3≤n i := fun h=>hh ⟨i,h⟩
      have hm := multiplicities_nonneg a (tetraProfile w.val i)
      change n i%2=1 at hi
      have he : (n i:Int)=multiplicities a (tetraProfile w.val i) := Int.toNat_of_nonneg hm
      rw [ho]
      omega

private theorem singleton_mask_length (a : Cube) (w : Fin 256) (hw : tetraWords.contains w.val)
    (h : ∀ p : Fin 8, multiplicities a p=(bit w.val p.val:Int)) :
    a.length=4 := by
  have hh := multiplicities_total a
  change (multiplicities a 0).toNat+(multiplicities a 1).toNat+(multiplicities a 2).toNat+
    (multiplicities a 3).toNat+(multiplicities a 4).toNat+(multiplicities a 5).toNat+
    (multiplicities a 6).toNat+(multiplicities a 7).toNat=a.length at hh
  simp only [h,Int.toNat_natCast] at hh
  rcases tetra_mask_cases w hw with he|he <;> rw [he] at hh <;> exact hh.symm

set_option maxRecDepth 8192 in
private theorem mixed_word_side_counts : ∀ w : Fin 256, parityWords.contains w.val →
    w.val≠0 → w.val≠255 → w.val≠105 → w.val≠150 →
    (fourEvenCount (fun i=>bit w.val (tetraProfile 105 i).val)=2 ∧
      fourEvenCount (fun i=>bit w.val (tetraProfile 150 i).val)=2) := by decide

private theorem fourEvenCount_congr_mod (f g : Fin 4→Nat) (he : ∀ i, f i%2=g i%2) :
    fourEvenCount f=fourEvenCount g := by
  simp [fourEvenCount,List.countP_cons,he]

private theorem bit_mod_two (w p : Nat) : bit w p%2=bit w p := by
  rcases bits_range w p with h|h <;> rw [h] <;> decide

private theorem centred_word (xs : Cube) (hc : 0<fibre xs 0) :
    parityWords.contains (parityBits (multiplicities xs)) := by
  obtain ⟨d,hd,hm⟩ := (signed_positive_iff xs 0).mp hc
  have hp (j : Fin 4) : moment (multiplicities xs) j%2=0 := by
    have h := moments_mod_two (multiplicities xs) d hd j
    rw [congrFun hm j,Pi.zero_apply] at h
    omega
  exact (parity_word_classification ⟨_,parityBits_lt _⟩) ▸ parityBits_even _ hp

#print axioms tetra_split
#print axioms odd_tetra_singletons_or_mass
#print axioms centred_word

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

private theorem score_fibre_comm (a b : Cube) (t : Score) :
    fibre (a++b) t=fibre (b++a) t := signed_perm (List.perm_append_comm.map cubeScore) t

/-- Full-support dispatch for the one strong induction on total multiplicity. -/
theorem cf3_full_support_step (xs : Cube) (x y z : Int)
    (hfull : ∀ p : Fin 8, 0<multiplicities xs p)
    (hc : 0<fibre xs 0)
    (smaller : ∀ ns : Cube, ns.length<xs.length → 0<fibre ns 0 →
      fibre ns (doubledTarget x y z)≤fibre ns 0) :
    fibre xs (doubledTarget x y z)≤fibre xs 0 := by
  let t := doubledTarget x y z
  have ht : t 3=0 := by rfl
  by_cases orig : x=0 ∧ y=0 ∧ z=0
  · obtain ⟨hx,hy,hz⟩ := orig
    have hh : doubledTarget x y z=0 := by
      rw [hx,hy,hz]
      funext i
      rcases finFour i with rfl|rfl|rfl|rfl <;> rfl
    rw [hh]
  by_cases hEven : (x+y+z)%2=0
  · exact Nat.le_of_lt (strict_even_cube xs x y z (by omega) hEven hc)
  have ho : (x+y+z)%2=1 := by omega
  obtain ⟨a,b,hperm,hma,hmb,ha_n,hb_n⟩ := tetra_split xs
  have hF (v : Score) : fibre (a++b) v=fibre xs v := signed_perm (hperm.map cubeScore) v
  have hac : 0<fibre (a++b) 0 := by rwa [hF]
  rw [←hF 0,←hF (doubledTarget x y z)]
  have hlen : a.length+b.length=xs.length := by simpa using hperm.length_eq
  have hn (p : Fin 8) : multiplicities (a++b) p=multiplicities xs p := by
    rw [←multiplicities_count,←multiplicities_count,hperm.count_eq]
  have ha (p : Fin 8) (hp : bit 105 p.val=0) : multiplicities a p=0 := by simp [ha_n,hp]
  have hb (p : Fin 8) (hp : bit 150 p.val=0) : multiplicities b p=0 := by simp [hb_n,hp]
  have haf (p : Fin 8) (hp : bit 105 p.val=1) : 0<multiplicities a p := by simpa [ha_n,hp] using hfull p
  have hbf (p : Fin 8) (hp : bit 150 p.val=1) : 0<multiplicities b p := by simpa [hb_n,hp] using hfull p
  have hna : a≠[] := by intro he; simpa [he,multiplicities] using haf 0 (by decide)
  have hnb : b≠[] := by intro he; simpa [he,multiplicities] using hbf 1 (by decide)
  have hsa : oneSide 105 (a.map cubeScore) := by
    intro v hv; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
    exact ⟨p,hma p hp,rfl⟩
  have hsb : oneSide 150 (b.map cubeScore) := by
    intro v hv; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
    exact ⟨p,hmb p hp,rfl⟩
  have hsize : 6<a.length+b.length := by
    have hh := multiplicities_total xs
    change (multiplicities xs 0).toNat+(multiplicities xs 1).toNat+(multiplicities xs 2).toNat+
      (multiplicities xs 3).toNat+(multiplicities xs 4).toNat+(multiplicities xs 5).toNat+
      (multiplicities xs 6).toNat+(multiplicities xs 7).toNat=xs.length at hh
    have h0 := hfull 0; have h1 := hfull 1; have h2 := hfull 2; have h3 := hfull 3
    have h4 := hfull 4; have h5 := hfull 5; have h6 := hfull 6; have h7 := hfull 7
    omega
  have hsmall : ∀ ns : Cube, ns.length<a.length+b.length → 0<fibre ns 0 →
      fibre ns (doubledTarget x y z)≤fibre ns 0 := by simpa only [hlen] using smaller
  let w := parityBits (multiplicities (a++b))
  let wa : Fin 256 := ⟨105,by decide⟩
  let wb : Fin 256 := ⟨150,by decide⟩
  have hw : parityWords.contains w := centred_word _ hac
  have hpar (p : Fin 8) : multiplicities (a++b) p%2=(bit w p.val:Int) := (parityBits_at _ p).symm
  have haPar (p : Fin 8) (hp : bit 105 p.val=1) :
      multiplicities a p%2=(bit w p.val:Int) := by rw [ha_n p,if_pos hp,←hn,hpar]
  have hbPar (p : Fin 8) (hp : bit 150 p.val=1) :
      multiplicities b p%2=(bit w p.val:Int) := by rw [hb_n p,if_pos hp,←hn,hpar]
  have haMod (i : Fin 4) :
      (multiplicities a (tetraProfile 105 i)).toNat%2=bit w (tetraProfile 105 i).val := by
    have hh := haPar (tetraProfile 105 i) (tetraProfile_inside wa (by decide) i)
    have hnon := multiplicities_nonneg a (tetraProfile 105 i)
    omega
  have hbMod (i : Fin 4) :
      (multiplicities b (tetraProfile 150 i)).toNat%2=bit w (tetraProfile 150 i).val := by
    have hh := hbPar (tetraProfile 150 i) (tetraProfile_inside wb (by decide) i)
    have hnon := multiplicities_nonneg b (tetraProfile 150 i)
    omega
  by_cases hz : w=0
  · exact even_multiplicities_centre (a++b) (fun p=>by rw [hpar,hz]; simp [bit]) _
  by_cases hCube : w=255
  · have hbit : ∀ p : Fin 8, bit 255 p.val=1 := by decide
    have hOdd (p : Fin 8) : multiplicities (a++b) p%2=1 := by rw [hpar,hCube,hbit]; rfl
    have haOdd (i : Fin 4) :
        (multiplicities a (tetraProfile 105 i)).toNat%2=1 := by rw [haMod,hCube,hbit]
    have hbOdd (i : Fin 4) :
        (multiplicities b (tetraProfile 150 i)).toNat%2=1 := by rw [hbMod,hCube,hbit]
    have hsA := odd_tetra_singletons_or_mass a wa (by decide) ha haOdd
    have hsB := odd_tetra_singletons_or_mass b wb (by decide) hb hbOdd
    rcases hsA with hsA|hsA
    · exact singleton_f4_centre a b wa wb (Or.inl ⟨rfl,rfl⟩)
        (singleton_mask_length a wa (by decide) hsA)
        (fun p=>by have he : multiplicities a p=(bit 105 p.val:Int) := hsA p; have hb := bits_range 105 p.val; omega)
        hma hmb ha hb hOdd t
    · rcases hsB with hsB|hsB
      · rw [score_fibre_comm a b,score_fibre_comm a b]
        exact singleton_f4_centre b a wb wa (Or.inr ⟨rfl,rfl⟩)
          (singleton_mask_length b wb (by decide) hsB)
          (fun p=>by have he : multiplicities b p=(bit 150 p.val:Int) := hsB p; have hb := bits_range 150 p.val; omega)
          hmb hma hb ha (fun p=>by rw [multiplicities_append,add_comm,←multiplicities_append]; exact hOdd p) t
      · exact f4_odd_centre a b hna hnb hsa hsb ha hb haf hbf haOdd hbOdd hOdd
          hsA hsB hsize x y z ho hac hsmall
  by_cases h150 : w=150
  · have hbOdd (i : Fin 4) :
        (multiplicities b (tetraProfile 150 i)).toNat%2=1 := by
      rw [hbMod,h150]; exact tetraProfile_inside wb (by decide) i
    rcases odd_tetra_singletons_or_mass b wb (by decide) hb hbOdd with hs|hu
    · rw [score_fibre_comm a b,score_fibre_comm a b]
      exact singleton_fc_centre b a wa (by decide)
        (fun p=>by change multiplicities b p=1-(bit 105 p.val:Int); have h : multiplicities b p=(bit 150 p.val:Int) := hs p; have hh := complementary_tetra_word p; omega)
        (fun p=>by
          rcases bits_range 105 p.val with h|h
          · rw [ha p h]; rfl
          · rw [haPar p h,h150,(complementary_tetra_bits p).1 h]; rfl)
        ha t ht (by rwa [←score_fibre_comm a b])
    · exact f1_odd_centre a b hna hnb hsa hsb ha hb haf hbf (Or.inl h150)
        ⟨fun _=>hu,fun h=>by change w=105 at h; omega⟩ hsize x y z ho hac hsmall
  by_cases h105 : w=105
  · have haOdd (i : Fin 4) :
        (multiplicities a (tetraProfile 105 i)).toNat%2=1 := by
      rw [haMod,h105]; exact tetraProfile_inside wa (by decide) i
    rcases odd_tetra_singletons_or_mass a wa (by decide) ha haOdd with hs|hu
    · exact singleton_fc_centre a b wb (by decide)
        (fun p=>by change multiplicities a p=1-(bit 150 p.val:Int); have h : multiplicities a p=(bit 105 p.val:Int) := hs p; have hh := complementary_tetra_word p; omega)
        (fun p=>by
          rcases bits_range 150 p.val with h|h
          · rw [hb p h]; rfl
          · rw [hbPar p h,h105,(complementary_tetra_bits p).2 h]; rfl)
        hb t ht hac
    · exact f1_odd_centre a b hna hnb hsa hsb ha hb haf hbf (Or.inr h105)
        ⟨fun h=>False.elim (h150 h),fun _=>hu⟩ hsize x y z ho hac hsmall
  obtain ⟨hla,hlb⟩ := mixed_word_side_counts ⟨w,parityBits_lt _⟩ hw hz hCube h105 h150
  have hEa : fourEvenCount (fun i=>(multiplicities a (tetraProfile 105 i)).toNat)=2 :=
    (fourEvenCount_congr_mod _ _ (fun i=>by rw [haMod,bit_mod_two])).trans hla
  have hEb : fourEvenCount (fun i=>(multiplicities b (tetraProfile 150 i)).toNat)=2 :=
    (fourEvenCount_congr_mod _ _ (fun i=>by rw [hbMod,bit_mod_two])).trans hlb
  have hwMixed : evenWord w && !(tetraWords.contains w) := by
    have he := (parity_word_classification ⟨w,parityBits_lt _⟩).trans hw
    simp [he,tetraWords,h105,h150]
  have hNonzero : ∃ p, multiplicities (a++b) p%2=1 := by
    by_contra hb
    have he (p : Fin 8) : multiplicities (a++b) p%2=0 := by
      have hh : multiplicities (a++b) p%2≠1 := fun h=>hb ⟨p,h⟩
      omega
    apply hz
    simp [w,parityBits,parityDigit,he]
  exact mixed_odd_centre a b hna hnb hsa hsb ha hb haf hbf hEa hEb hsize
    hwMixed hNonzero x y z ho hac hsmall

#print axioms cf3_full_support_step

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

set_option maxRecDepth 8192 in
private theorem support_lt_eight : ∀ s : Fin 256, s.val≠255 → supportCount s.val<8 := by decide

private theorem full_support_mask (xs : Cube) (h : cfSupportMask (multiplicities xs)=255) :
    ∀ p : Fin 8, 0<multiplicities xs p := by
  have hh : ∀ p : Fin 8, bit 255 p.val=1 := by decide
  intro p
  have hv := cf_support_mask_at (multiplicities xs) p
  rw [h,hh] at hv
  split at hv <;> omega

/-- Presence of all four profiles on at least one tetrahedral side. -/
def hasFullTetraSide (xs : Cube) : Prop :=
  (∀ p : Fin 8, bit 105 p.val=1 → 0<multiplicities xs p) ∨
    (∀ p : Fin 8, bit 150 p.val=1 → 0<multiplicities xs p)

/-- A missing profile on each side prevents every pure tetrahedral residue
from reaching an odd target. The threshold theorem then gives strict domination. -/
theorem cf3_both_tetra_sides_incomplete (xs : Cube) (x y z : Int)
    (ha : ∃ p : Fin 8, bit 105 p.val=1 ∧ multiplicities xs p=0)
    (hb : ∃ p : Fin 8, bit 150 p.val=1 ∧ multiplicities xs p=0)
    (hodd : (x+y+z)%2=1) (hc : 0<fibre xs 0) :
    fibre xs (doubledTarget x y z)<fibre xs 0 := by
  apply strict_if_no_loaded_tetra xs x y z (by omega) _ hc
  rintro (⟨h0,h1,h2,h3⟩ | ⟨h0,h1,h2,h3⟩)
  · obtain ⟨p,hp,hzero⟩ := ha
    rcases finEight p with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [hzero] at h0
      obtain ⟨hl,hu⟩ := abs_le.mp h0
      omega
    · exact (by decide : bit 105 (1:Fin 8).val≠1) hp
    · exact (by decide : bit 105 (2:Fin 8).val≠1) hp
    · rw [hzero] at h1
      obtain ⟨hl,hu⟩ := abs_le.mp h1
      omega
    · exact (by decide : bit 105 (4:Fin 8).val≠1) hp
    · rw [hzero] at h2
      obtain ⟨hl,hu⟩ := abs_le.mp h2
      omega
    · rw [hzero] at h3
      obtain ⟨hl,hu⟩ := abs_le.mp h3
      omega
    · exact (by decide : bit 105 (7:Fin 8).val≠1) hp
  · obtain ⟨p,hp,hzero⟩ := hb
    rcases finEight p with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (by decide : bit 150 (0:Fin 8).val≠1) hp
    · rw [hzero] at h3
      obtain ⟨hl,hu⟩ := abs_le.mp h3
      omega
    · rw [hzero] at h2
      obtain ⟨hl,hu⟩ := abs_le.mp h2
      omega
    · exact (by decide : bit 150 (3:Fin 8).val≠1) hp
    · rw [hzero] at h1
      obtain ⟨hl,hu⟩ := abs_le.mp h1
      omega
    · exact (by decide : bit 150 (5:Fin 8).val≠1) hp
    · exact (by decide : bit 150 (6:Fin 8).val≠1) hp
    · rw [hzero] at h0
      obtain ⟨hl,hu⟩ := abs_le.mp h0
      omega

/-- The catalogue of incomplete supports can be reduced to those with a full side. -/
theorem cf3_incomplete_without_full_side (xs : Cube) (x y z : Int)
    (hshape : ¬hasFullTetraSide xs) (ho : (x+y+z)%2=1) (hc : 0<fibre xs 0) :
    fibre xs (doubledTarget x y z)≤fibre xs 0 := by
  have missing (w : Nat) (h : ¬∀ p : Fin 8, bit w p.val=1 → 0<multiplicities xs p) :
      ∃ p : Fin 8, bit w p.val=1 ∧ multiplicities xs p=0 := by
    push_neg at h
    obtain ⟨p,hp,hn⟩ := h
    have hh := multiplicities_nonneg xs p
    exact ⟨p,hp,by omega⟩
  exact Nat.le_of_lt (cf3_both_tetra_sides_incomplete xs x y z
    (missing 105 (fun h=>hshape (Or.inl h))) (missing 150 (fun h=>hshape (Or.inr h))) ho hc)

#print axioms cf3_both_tetra_sides_incomplete
#print axioms cf3_incomplete_without_full_side



/-- The remaining induction assumptions are exactly the three audited incomplete-support classes. -/
theorem cf3_from_incomplete_cases (x y z : Int)
    (k2 : ∀ ns : Cube, supportCount (cfSupportMask (multiplicities ns))≤5 →
      parityBits (multiplicities ns)≠0 → hasFullTetraSide ns →
      (x+y+z)%2=1 → 0<fibre ns 0 → fibre ns (doubledTarget x y z)≤fibre ns 0)
    (fd : ∀ ns : Cube, 5<supportCount (cfSupportMask (multiplicities ns)) →
      supportCount (cfSupportMask (multiplicities ns))<8 →
      tetraWords.contains (parityBits (multiplicities ns)) →
      (x+y+z)%2=1 → 0<fibre ns 0 → fibre ns (doubledTarget x y z)≤fibre ns 0)
    (fe : ∀ ns : Cube, 5<supportCount (cfSupportMask (multiplicities ns)) →
      supportCount (cfSupportMask (multiplicities ns))<8 →
      tetraWords.contains (parityBits (multiplicities ns))=false →
      parityBits (multiplicities ns)≠0 → hasFullTetraSide ns →
      (let s := cfSupportMask (multiplicities ns)
       sideCount s 105=2 ∨ sideCount s 105=3 ∨ sideCount s 150=2 ∨ sideCount s 150=3) →
      (x+y+z)%2=1 → 0<fibre ns 0 → fibre ns (doubledTarget x y z)≤fibre ns 0)
    (xs : Cube) (hc : 0<fibre xs 0) : fibre xs (doubledTarget x y z)≤fibre xs 0 := by
  by_cases hnil : xs=[]
  · subst xs
    exact cf3_empty_centre _
  by_cases hxyz : x=0 ∧ y=0 ∧ z=0
  · obtain ⟨hx,hy,hz⟩ := hxyz
    have hh : doubledTarget x y z=0 := by
      rw [hx,hy,hz]
      funext i
      rcases finFour i with rfl|rfl|rfl|rfl <;> rfl
    rw [hh]
  by_cases hEven : (x+y+z)%2=0
  · exact Nat.le_of_lt (strict_even_cube xs x y z (by omega) hEven hc)
  have ho : (x+y+z)%2=1 := by omega
  let s := cfSupportMask (multiplicities xs)
  let w := parityBits (multiplicities xs)
  by_cases hsf : s=255
  · apply cf3_full_support_step xs x y z (full_support_mask xs hsf) hc
    intro ns hlen hc'
    exact cf3_from_incomplete_cases x y z k2 fd fe ns hc'
  by_cases hwz : w=0
  · exact even_multiplicities_centre xs (fun p=>by
      have hh := parityBits_at (multiplicities xs) p
      change (bit w p.val:Int)=_ at hh
      rw [hwz] at hh
      simpa [bit] using hh.symm) _
  by_cases hshape : ¬hasFullTetraSide xs
  · exact cf3_incomplete_without_full_side xs x y z hshape ho hc
  have hside : hasFullTetraSide xs := Classical.not_not.mp hshape
  by_cases hss : supportCount s≤5
  · exact k2 xs hss hwz hside ho hc
  have hgt : 5<supportCount s := Nat.lt_of_not_ge hss
  have hlt : supportCount s<8 := support_lt_eight ⟨s,parityBits_lt _⟩ hsf
  by_cases hwt : tetraWords.contains w
  · exact fd xs hgt hlt hwt ho hc
  have hedge : sideCount s 105=2 ∨ sideCount s 105=3 ∨ sideCount s 150=2 ∨ sideCount s 150=3 := by
    have hh : (auditedCF3Cases s w).countP id=1 := (cf_real_input_audit xs hnil hc).2
    by_contra ht
    simp [auditedCF3Cases,hsf,hwz,hss,ht,List.countP_cons] at hh
    exact hwt (List.contains_iff_mem.mpr hh.1)
  exact fe xs hgt hlt (Bool.eq_false_iff.mpr hwt) hwz hside hedge ho hc
termination_by xs.length

#print axioms cf3_from_incomplete_cases

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

private def altSign : Nat→Int
  | 0 => 1
  | k+1 => -altSign k

private def alternatingPrefix (f : Nat→Int) : Nat→Int
  | 0 => f 0
  | k+1 => alternatingPrefix f k+altSign (k+1)*f (k+1)

private theorem choosePascal_decreases_beyond_half (n k : Nat) (hk : n/2≤k) :
    choosePascal n (k+1)≤choosePascal n k := by
  by_cases h : k+1≤n
  · by_cases hm : n≤2*k
    · rw [←choosePascal_symmetric n (k+1) h,←choosePascal_symmetric n k (by omega)]
      exact choosePascal_increasing_half n _ _ (by omega) (by omega)
    · have he : n-k=k+1 := by omega
      exact Nat.le_of_eq (he ▸ choosePascal_symmetric n k (by omega))
  · rw [choosePascal_outside n _ (by omega)]
    exact Nat.zero_le _

/-- Exact alternating Pascal prefix, using integers throughout. -/
theorem alternating_pascal_prefix (n k : Nat) :
    alternatingPrefix (fun j=>(choosePascal (n+1) j:Int)) k =
      altSign k*(choosePascal n k:Int) := by
  induction k with
  | zero => simp [alternatingPrefix,altSign,choosePascal_zero]
  | succ k ih =>
    rw [alternatingPrefix,ih]
    have hh : choosePascal (n+1) (k+1)=choosePascal n k+choosePascal n (k+1) := rfl
    rw [hh,Nat.cast_add]
    simp only [altSign,mul_add,neg_mul]
    omega

private def evenTailDrop (m k : Nat) : Int :=
  (choosePascal (2*m) (m+k):Int)-choosePascal (2*m) (m+k+1)

private def oddTailDrop (m k : Nat) : Int :=
  (choosePascal (2*m-1) (m+k):Int)-choosePascal (2*m-1) (m+k+1)

private theorem tail_drop_zero (m : Nat) (hm : 0<m) :
    evenTailDrop m 0 = oddTailDrop m 0 := by
  let n := 2*m-1
  have hn : n+1=2*m := by unfold n; omega
  have hh : n-(m-1)=m := by unfold n; omega
  have hp := choosePascal_symmetric n (m-1) (by unfold n; omega)
  rw [hh] at hp
  have hc : choosePascal (n+1) m=choosePascal n (m-1)+choosePascal n m := by
    have hh := show m-1+1=m by omega
    have he : choosePascal (n+1) (m-1+1)=choosePascal n (m-1)+choosePascal n (m-1+1) := rfl
    rwa [hh] at he
  have hd : choosePascal (n+1) (m+1)=choosePascal n m+choosePascal n (m+1) := rfl
  change (choosePascal (2*m) m:Int)-choosePascal (2*m) (m+1)=
    (choosePascal n m:Int)-choosePascal n (m+1)
  rw [←hn,hc,hd,hp]
  simp only [Nat.cast_add]
  omega

private theorem tail_drop_succ (m k : Nat) (hm : 0<m) :
    evenTailDrop m (k+1) = oddTailDrop m k+oddTailDrop m (k+1) := by
  let n := 2*m-1
  let j := m+k
  have hn : n+1=2*m := by unfold n; omega
  have ha : choosePascal (n+1) (j+1)=choosePascal n j+choosePascal n (j+1) := rfl
  have hb : choosePascal (n+1) (j+1+1)=choosePascal n (j+1)+choosePascal n (j+1+1) := rfl
  change (choosePascal (2*m) (j+1):Int)-choosePascal (2*m) (j+1+1)=
    ((choosePascal n j:Int)-choosePascal n (j+1))+
      ((choosePascal n (j+1):Int)-choosePascal n (j+1+1))
  rw [←hn,ha,hb]
  simp only [Nat.cast_add]
  omega

/-- The parity correction used for the coefficient-two row of K2 (T2′).
The proof telescopes Pascal differences and includes all endpoints. -/
theorem alternating_binomial_tail_drop (m k : Nat) (hm : 0<m) :
    alternatingPrefix (evenTailDrop m) k = altSign k*oddTailDrop m k ∧ 0≤oddTailDrop m k := by
  constructor
  · induction k with
    | zero => simp [alternatingPrefix,altSign,tail_drop_zero m hm]
    | succ k ih =>
      rw [alternatingPrefix,ih,tail_drop_succ m k hm]
      simp only [altSign,mul_add,neg_mul]
      omega
  · have hh := choosePascal_decreases_beyond_half (2*m-1) (m+k) (by omega)
    unfold oddTailDrop
    omega

#print axioms alternating_pascal_prefix
#print axioms alternating_binomial_tail_drop

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

def fullSideMask (s : Nat) : Bool := maskSubset 105 s || maskSubset 150 s

theorem cf3_full_side_mask_iff (xs : Cube) :
    fullSideMask (cfSupportMask (multiplicities xs))=true ↔ hasFullTetraSide xs := by
  let s := cfSupportMask (multiplicities xs)
  have he (w : Nat) : maskSubset w s=true ↔
      ∀ p : Fin 8, bit w p.val=1 → 0<multiplicities xs p := by
    simp only [maskSubset,List.all_eq_true,List.mem_range,decide_eq_true_eq]
    constructor
    · intro h p hp
      have hh := h p.val p.isLt
      have hb := cf_support_mask_at (multiplicities xs) p
      change (bit s p.val:Int)=_ at hb
      by_contra hn
      rw [if_neg hn] at hb
      omega
    · intro h j hj
      let p : Fin 8 := ⟨j,hj⟩
      change bit w p.val≤bit s p.val
      rcases bits_range w p.val with h0|h1
      · omega
      · have hb := cf_support_mask_at (multiplicities xs) p
        change (bit s p.val:Int)=_ at hb
        rw [if_pos (h p h1)] at hb
        omega
  simp [fullSideMask,hasFullTetraSide,he,s]

def residualK2Pairs : List (Nat×Nat) := auditedCF3Pairs.filter fun (s,w)=>
  (auditedCF3Cases s w)[2]?.getD false && fullSideMask s

def residualFePairs : List (Nat×Nat) := auditedCF3Pairs.filter fun (s,w)=>
  (auditedCF3Cases s w)[4]?.getD false && fullSideMask s

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem cf3_reduced_support_catalogue :
    residualK2Pairs.length=10 ∧ residualFePairs.length=72 ∧
    residualK2Pairs.all (fun (_,w)=>tetraWords.contains w)=true ∧
    residualK2Pairs.countP (fun (s,_)=>decide (supportCount s=4))=2 := by decide

#print axioms cf3_full_side_mask_iff
#print axioms cf3_reduced_support_catalogue

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

/-- A finite interval of integer indices, with consecutive indices listed once. -/
def integerWindow (a : Int) (n : Nat) : List Int :=
  (List.range n).map fun j : Nat=>a+(j:Int)

def windowMass (f : Int→Nat) (a : Int) (n : Nat) : Nat := sumN (integerWindow a n) f

theorem mem_integer_window (a t : Int) (n : Nat) :
    t∈integerWindow a n ↔ a≤t ∧ t<a+n := by
  constructor
  · intro hm
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
    have := List.mem_range.mp hj
    omega
  · rintro ⟨hlo,hhi⟩
    refine List.mem_map.mpr ⟨(t-a).toNat,List.mem_range.mpr (by omega),by omega⟩

private theorem window_map_nodup {α β : Type} (f : α→β) (hf : Function.Injective f)
    (xs : List α) (h : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha,hx⟩ := List.nodup_cons.mp h
    apply List.nodup_cons.mpr
    refine ⟨?_,ih hx⟩
    intro hm
    obtain ⟨b,hb,he⟩ := List.mem_map.mp hm
    exact ha (hf he ▸ hb)

private theorem integer_window_nodup (a : Int) (n : Nat) :
    (integerWindow a n).Nodup := by
  unfold integerWindow
  apply window_map_nodup _ _ _ List.nodup_range
  intro i j h
  change a+(i:Int)=a+(j:Int) at h
  omega

theorem window_mass_last (f : Int→Nat) (a : Int) (n : Nat) :
    windowMass f a (n+1)=windowMass f a n+f (a+n) := by
  simp [windowMass,integerWindow,List.range_succ,sumN]

theorem window_mass_first (f : Int→Nat) (a : Int) (n : Nat) :
    windowMass f a (n+1)=f a+windowMass f (a+1) n := by
  unfold windowMass integerWindow
  rw [List.range_succ_eq_map]
  simp only [List.map_cons,List.map_map,Function.comp_def,sumN,List.sum_cons,Nat.cast_zero,add_zero]
  congr 3
  funext j
  congr 1
  omega

private theorem window_mass_grow (f : Int→Nat) (a : Int) (n : Nat) :
    windowMass f (a-1) (n+2)=f (a-1)+windowMass f a n+f (a+n) := by
  rw [show n+2=(n+1)+1 by omega,window_mass_first,show a-1+1=a by omega,window_mass_last,add_assoc]

theorem even_row_nonneg_argument (m k : Nat) :
    evenRowWeight m k=choosePascal (2*m) (m+k) := by
  by_cases hk : k≤m
  · have hh : |(k:Int)|≤(m:Int) := by simpa [abs_of_nonneg (by omega : (0:Int)≤k)] using hk
    rw [evenRowWeight,if_pos hh]
    congr 1
  · have hh : ¬|(k:Int)|≤(m:Int) := by
      rw [abs_of_nonneg (by omega : (0:Int)≤k)]
      omega
    rw [evenRowWeight,if_neg hh,choosePascal_outside]
    omega

theorem even_row_symmetric (m : Nat) (k : Int) : evenRowWeight m (-k)=evenRowWeight m k := by
  unfold evenRowWeight
  rw [abs_neg]
  split
  · rename_i h
    obtain ⟨hl,hu⟩ := abs_le.mp h
    have he : ((m:Int)+ -k).toNat=2*m-((m:Int)+k).toNat := by omega
    rw [he,choosePascal_symmetric _ _ (by omega)]
  · rfl

theorem even_row_radial_mono (m : Nat) (u v : Int) (h : |u|≤|v|) :
    evenRowWeight m v≤evenRowWeight m u := by
  have he (t : Int) : evenRowWeight m t=evenRowWeight m t.natAbs := by
    by_cases h : 0≤t
    · congr 1
      exact (Int.natAbs_of_nonneg h).symm
    · have hh : (t.natAbs:Int)= -t := by omega
      rw [hh,even_row_symmetric]
  rw [he v,he u,even_row_nonneg_argument,even_row_nonneg_argument]
  have hr : u.natAbs≤v.natAbs := by
    have hu := Int.natCast_natAbs u
    have hv := Int.natCast_natAbs v
    omega
  by_cases hv : v.natAbs≤m
  · rw [←choosePascal_symmetric (2*m) (m+v.natAbs) (by omega),
        ←choosePascal_symmetric (2*m) (m+u.natAbs) (by omega)]
    exact choosePascal_increasing_half _ _ _ (by omega) (by omega)
  · rw [choosePascal_outside _ _ (by omega)]
    exact Nat.zero_le _

def evenWindow (m : Nat) (start : Int) (n : Nat) : Nat :=
  windowMass (fun j=>evenRowWeight m (2*j)) start n

def oddWindow (m : Nat) (start : Int) (n : Nat) : Nat :=
  windowMass (fun j=>evenRowWeight m (2*j+1)) start n

theorem even_window_max (m n : Nat) (start : Int) :
    evenWindow m start (2*n)≤evenWindow m (1-(n:Int)) (2*n) := by
  cases n with
  | zero => simp [evenWindow,windowMass,integerWindow,sumN]
  | succ k =>
    let n := k+1
    let l := 1-(n:Int)
    let W := fun a=>evenWindow m a (2*n)
    have hstep (a : Int) :
        W a+evenRowWeight m (2*(a+2*n))=W (a+1)+evenRowWeight m (2*a) := by
      let f := fun j=>evenRowWeight m (2*j)
      let r := 2*n-1
      have hr : r+1=2*n := by dsimp [r,n]; omega
      have ha := window_mass_first f a r
      have hb := window_mass_last f (a+1) r
      rw [hr] at ha hb
      have he : a+1+(r:Int)=a+2*n := by omega
      change windowMass f a (2*n)+f (a+2*n)=windowMass f (a+1) (2*n)+f a
      rw [ha,hb,he]
      omega
    have hleft (a : Int) (ha : a<l) : W a≤W (a+1) := by
      have hb := even_row_radial_mono m (2*(a+2*n)) (2*a) (by
        dsimp [l] at ha
        rw [abs_of_nonpos (by omega : 2*a≤0)]
        exact abs_le.mpr ⟨by omega,by omega⟩)
      have hh := hstep a
      omega
    have hright (a : Int) (ha : l≤a) : W (a+1)≤W a := by
      have hb := even_row_radial_mono m (2*a) (2*(a+2*n)) (by
        dsimp [l] at ha
        rw [abs_of_nonneg (by omega : 0≤2*(a+2*n))]
        exact abs_le.mpr ⟨by omega,by omega⟩)
      have hh := hstep a
      omega
    have htr (d : Nat) : W (l+d)≤W l := by
      induction d with
      | zero => simpa
      | succ d ih =>
        rw [show l+(d+1:Nat)=l+d+1 by omega]
        exact le_trans (hright _ (by omega)) ih
    have htl (d : Nat) : W (l-d)≤W l := by
      induction d with
      | zero => simpa
      | succ d ih =>
        have hd := hleft (l-(d+1:Nat)) (by omega)
        rw [show l-(d+1:Nat)+1=l-d by omega] at hd
        exact le_trans hd ih
    change W start≤W l
    by_cases h : start≤l
    · simpa only [show l-((l-start).toNat:Int)=start by omega] using htl (l-start).toNat
    · simpa only [show l+((start-l).toNat:Int)=start by omega] using htr (start-l).toNat

#print axioms mem_integer_window
#print axioms even_row_radial_mono
#print axioms even_window_max

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

private def centralEvenWindow (m k : Nat) : Nat := evenWindow m (1-(k:Int)) (2*k)
private def centralOddWindow (m k : Nat) : Nat := oddWindow m (-(k:Int)) (2*k)

private theorem central_even_grow (m k : Nat) :
    centralEvenWindow m (k+1)=centralEvenWindow m k+evenRowWeight m (2*k)+evenRowWeight m (2*(k+1):Int) := by
  let f := fun j : Int=>evenRowWeight m (2*j)
  have hh := window_mass_grow f (1-(k:Int)) (2*k)
  have hl : 1-((k+1:Nat):Int)=1-(k:Int)-1 := by omega
  have hn : 2*(k+1)=2*k+2 := by omega
  have h0 : 2*(1-(k:Int)-1)= -(2*(k:Int)) := by omega
  have h1 : 2*(1-(k:Int)+(2*k:Nat))=2*(k+1:Nat) := by omega
  unfold centralEvenWindow evenWindow
  rw [hl,hn]
  change windowMass f (1-(k:Int)-1) (2*k+2) =
    windowMass f (1-(k:Int)) (2*k)+evenRowWeight m (2*k)+evenRowWeight m (2*(k+1):Int)
  rw [hh]
  dsimp only [f]
  rw [h0,h1,even_row_symmetric]
  push_cast
  omega

private theorem central_odd_grow (m k : Nat) :
    centralOddWindow m (k+1)=centralOddWindow m k+2*evenRowWeight m (2*k+1) := by
  let f := fun j : Int=>evenRowWeight m (2*j+1)
  have hh := window_mass_grow f (-(k:Int)) (2*k)
  have hl : -((k+1:Nat):Int)= -(k:Int)-1 := by omega
  have hn : 2*(k+1)=2*k+2 := by omega
  have h0 : 2*(-(k:Int)-1)+1= -(2*(k:Int)+1) := by omega
  have h1 : 2*(-(k:Int)+(2*k:Nat))+1=2*k+1 := by omega
  unfold centralOddWindow oddWindow
  rw [hl,hn]
  change windowMass f (-(k:Int)-1) (2*k+2) =
    windowMass f (-(k:Int)) (2*k)+2*evenRowWeight m (2*k+1)
  rw [hh]
  dsimp only [f]
  rw [h0,h1,even_row_symmetric]
  push_cast
  omega

private theorem central_window_difference (m k : Nat) (hm : 0<m) :
    (centralEvenWindow m (k+1):Int)-centralOddWindow m (k+1) = -oddTailDrop m (2*k+1) := by
  have hstep (j : Nat) :
      ((centralEvenWindow m (j+1):Int)-centralOddWindow m (j+1)) =
      ((centralEvenWindow m j:Int)-centralOddWindow m j)+evenTailDrop m (2*j)-evenTailDrop m (2*j+1) := by
    rw [central_even_grow,central_odd_grow]
    have h0 : (2*(j:Int))=((2*j:Nat):Int) := by omega
    have h1 : (2*(j:Int)+1)=((2*j+1:Nat):Int) := by omega
    have h2 : (2*((j:Int)+1))=((2*j+2:Nat):Int) := by omega
    rw [h0]
    have h1' : ((2*j:Nat):Int)+1=((2*j+1:Nat):Int) := by omega
    rw [h1',h2,even_row_nonneg_argument m (2*j),even_row_nonneg_argument m (2*j+1),even_row_nonneg_argument m (2*j+2)]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,evenTailDrop,←Nat.add_assoc,show m+2*j+1+1=m+2*j+2 by omega]
    omega
  induction k with
  | zero =>
    rw [hstep,tail_drop_zero m hm,tail_drop_succ m 0 hm]
    simp [centralEvenWindow,centralOddWindow,evenWindow,oddWindow,windowMass,integerWindow,sumN] <;> omega
  | succ k ih =>
    rw [hstep,ih]
    rw [show 2*(k+1)=2*k+1+1 by omega,tail_drop_succ _ _ hm,
      tail_drop_succ _ _ hm]
    have he : 2*k+1+1=2*k+2 := by omega
    simp only [he]
    omega

/-- K2 parity compensation. The best even window of 2k terms cannot beat the centred odd window. -/
theorem one_compensator_window (m k : Nat) (hm : 0<m) (a : Int) :
    evenWindow m a (2*k)≤oddWindow m (-(k:Int)) (2*k) := by
  apply le_trans (even_window_max m k a)
  change centralEvenWindow m k≤centralOddWindow m k
  cases k with
  | zero => simp [centralEvenWindow,centralOddWindow,evenWindow,oddWindow,windowMass,integerWindow,sumN]
  | succ k =>
    have hh := central_window_difference m k hm
    have hn := (alternating_binomial_tail_drop m (2*k+1) hm).2
    omega

#print axioms one_compensator_window

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

private theorem window_sum_perm {α : Type} {xs ys : List α} (hp : xs.Perm ys) (f : α→Nat) :
    sumN xs f=sumN ys f := by
  induction hp with
  | nil => rfl
  | cons a h ih => exact congrArg (fun n=>f a+n) ih
  | swap a b xs => simp only [sumN,List.map_cons,List.sum_cons]; ac_rfl
  | trans p q hp hq => exact hp.trans hq

private theorem sumN_nonzero_le {α : Type} [DecidableEq α] (xs ys : List α)
    (f g : α→Nat) (hn : xs.Nodup)
    (h : ∀ a∈xs, f a≠0 → a∈ys ∧ f a≤g a) : sumN xs f≤sumN ys g := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    have ⟨hna,hnx⟩ := List.nodup_cons.mp hn
    by_cases hz : f a=0
    · change f a+sumN xs f≤_
      rw [hz,zero_add]
      exact ih ys hnx (fun b hb=>h b (List.mem_cons_of_mem _ hb))
    · obtain ⟨hm,hg⟩ := h a (List.mem_cons_self ..) hz
      have hp := window_sum_perm (List.perm_cons_erase hm) g
      change sumN ys g=g a+sumN (ys.erase a) g at hp
      change f a+sumN xs f≤_
      rw [hp]
      apply Nat.add_le_add hg
      apply ih _ hnx
      intro b hb hnb
      obtain ⟨hy,hval⟩ := h b (List.mem_cons_of_mem _ hb) hnb
      exact ⟨(List.mem_erase_of_ne (by intro he; exact hna (he ▸ hb))).mpr hy,hval⟩

private def smallestRadius (r : Fin 4→Nat) : Nat := min (min (r 0) (r 1)) (min (r 2) (r 3))

private theorem smallestRadius_le (r : Fin 4→Nat) (i : Fin 4) : smallestRadius r≤r i := by
  rcases finFour i with rfl|rfl|rfl|rfl <;> unfold smallestRadius <;> omega

private theorem smallestRadius_attained (r : Fin 4→Nat) : ∃ i, r i=smallestRadius r := by
  unfold smallestRadius
  rcases min_choice (min (r 0) (r 1)) (min (r 2) (r 3)) with hh|hh
  · rcases min_choice (r 0) (r 1) with he|he
    · exact ⟨0,(hh.trans he).symm⟩
    · exact ⟨1,(hh.trans he).symm⟩
  · rcases min_choice (r 2) (r 3) with he|he
    · exact ⟨2,(hh.trans he).symm⟩
    · exact ⟨3,(hh.trans he).symm⟩

def oneCompBandMass (m : Nat) (phase : Int) (δ : Fin 4→Int) (r : Fin 4→Nat) : Nat :=
  sumN (integerWindow (-(m:Int)) (2*m+1))
    (fun j=>if ∀ i, |2*j+phase-δ i|≤2*(r i:Int)+1 then evenRowWeight m (2*j+phase) else 0)

private theorem odd_centre_band_window (m : Nat) (r : Fin 4→Nat) :
    oneCompBandMass m 1 0 r=oddWindow m (-((smallestRadius r+1:Nat):Int)) (2*(smallestRadius r+1)) := by
  let k := smallestRadius r+1
  let xs := integerWindow (-(m:Int)) (2*m+1)
  let ys := integerWindow (-(k:Int)) (2*k)
  let f := fun j=>if ∀ i, |2*j+1-(0:Fin 4→Int) i|≤2*(r i:Int)+1 then evenRowWeight m (2*j+1) else 0
  let g := fun j : Int=>evenRowWeight m (2*j+1)
  have he (j : Int) :
      (∀ i, |2*j+1-(0:Fin 4→Int) i|≤2*(r i:Int)+1) ↔ j∈ys := by
    rw [mem_integer_window]
    constructor
    · intro hr
      obtain ⟨i,hi⟩ := smallestRadius_attained r
      have hh := hr i
      rw [hi,Pi.zero_apply,sub_zero] at hh
      obtain ⟨h0,h1⟩ := abs_le.mp hh
      dsimp [k]; omega
    · intro hj i
      have hh := smallestRadius_le r i
      rw [Pi.zero_apply,sub_zero]
      apply abs_le.mpr
      dsimp [k] at hj
      omega
  change sumN xs f=sumN ys g
  apply Nat.le_antisymm
  · apply sumN_nonzero_le xs ys f g (integer_window_nodup _ _)
    intro j _ hz
    by_cases h : j∈ys
    · exact ⟨h,Nat.le_of_eq (if_pos ((he j).mpr h))⟩
    · exact False.elim (hz (if_neg (fun hbox=>h ((he j).mp hbox))))
  · apply sumN_nonzero_le ys xs g f (integer_window_nodup _ _)
    intro j hj hz
    refine ⟨?_,Nat.le_of_eq (if_pos ((he j).mpr hj)).symm⟩
    have hh : |2*j+1|≤(m:Int) := by
      by_contra hb
      exact hz (if_neg hb)
    rw [mem_integer_window]
    obtain ⟨hl,hu⟩ := abs_le.mp hh
    omega

/-- Uniform layer comparison for K2. Only the smallest of the four odd bands is needed. -/
theorem one_compensator_band (m : Nat) (hm : 0<m) (δ : Fin 4→Int)
    (ho : ∀ i, δ i%2=1) (r : Fin 4→Nat) :
    oneCompBandMass m 0 δ r≤oneCompBandMass m 1 0 r := by
  let k := smallestRadius r+1
  obtain ⟨i,hi⟩ := smallestRadius_attained r
  let c := (δ i-1)/2
  let start := c-(smallestRadius r:Int)
  have hbound : oneCompBandMass m 0 δ r≤evenWindow m start (2*k) := by
    apply sumN_nonzero_le _ _ _ _ (integer_window_nodup _ _)
    intro j _ hj
    have hb : ∀ q, |2*j+(0:Int)-δ q|≤2*(r q:Int)+1 := by
      by_contra hh
      exact hj (if_neg hh)
    refine ⟨?_,Nat.le_of_eq ((if_pos hb).trans (congrArg (evenRowWeight m) (Int.add_zero _)))⟩
    rw [mem_integer_window]
    have h := hb i
    rw [hi,add_zero] at h
    obtain ⟨hl,hu⟩ := abs_le.mp h
    have hp := ho i
    change start≤j ∧ j<start+((2*k:Nat):Int)
    dsimp [start,c,k]
    omega
  rw [odd_centre_band_window]
  exact hbound.trans (one_compensator_window m k hm start)

#print axioms one_compensator_band

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

def signedRowWeight (n : Nat) (d : Int) : Nat :=
  if |d|≤(n:Int) ∧ d%2=(n:Int)%2 then choosePascal n (((n:Int)+d)/2).toNat else 0

def oddRowHeight (s j : Nat) : Nat := choosePascal (2*s+1) (s+1+j)

private theorem odd_row_height_step (s j : Nat) :
    oddRowHeight s (j+1)≤oddRowHeight s j := by
  unfold oddRowHeight
  exact choosePascal_decreases_beyond_half (2*s+1) (s+1+j) (by omega)

private theorem odd_row_height_outside (s j : Nat) (h : s<j) : oddRowHeight s j=0 :=
  by
    have hh : 2*s+1=s+1+s := by omega
    apply choosePascal_outside (2*s+1) (s+1+j)
    rw [hh]
    exact Nat.add_lt_add_left h (s+1)

private theorem odd_int_abs_formula (d : Int) (h : d%2=1) :
    |d|=2*((d.natAbs/2:Nat):Int)+1 := by
  have he := Int.natCast_natAbs d
  by_cases hn : 0≤d
  · rw [abs_of_nonneg hn] at he ⊢
    omega
  · rw [abs_of_neg (by omega : d<0)] at he ⊢
    omega

theorem signed_row_odd_height (s : Nat) (d : Int) (h : d%2=1) :
    signedRowWeight (2*s+1) d=oddRowHeight s (d.natAbs/2) := by
  let j := d.natAbs/2
  have ha : |d|=2*(j:Int)+1 := odd_int_abs_formula d h
  have hpar : d%2=((2*s+1:Nat):Int)%2 := by omega
  by_cases hr : j≤s
  · have hx : |d|≤((2*s+1:Nat):Int) := by omega
    rw [signedRowWeight,if_pos ⟨hx,hpar⟩]
    change choosePascal (2*s+1) ((↑(2*s+1)+d)/2).toNat=choosePascal (2*s+1) (s+1+j)
    by_cases hz : 0≤d
    · rw [abs_of_nonneg hz] at ha
      congr 1
      omega
    · rw [abs_of_neg (by omega : d<0)] at ha
      have hk : ((↑(2*s+1)+d)/2).toNat=2*s+1-(s+1+j) := by omega
      rw [hk,choosePascal_symmetric _ _ (by omega)]
  · have hx : ¬|d|≤((2*s+1:Nat):Int) := by omega
    rw [signedRowWeight,if_neg (fun h=>hx h.1)]
    exact (odd_row_height_outside s j (by omega)).symm

private theorem odd_row_height_mono (s j n : Nat) (h : j≤n) :
    oddRowHeight s n≤oddRowHeight s j := by
  induction n generalizing j with
  | zero =>
    have : j=0 := by omega
    subst j
    rfl
  | succ n ih =>
    by_cases hj : j=n+1
    · subst j; rfl
    · exact le_trans (odd_row_height_step s n) (ih j (by omega))

def oddLayerDrop (s r : Nat) : Nat := oddRowHeight s r-oddRowHeight s (r+1)

private theorem odd_layer_telescope (s j n : Nat) :
    sumN (List.range n) (fun r=>if j≤r then oddLayerDrop s r else 0) =
      oddRowHeight s j-oddRowHeight s (max j n) := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    rw [List.range_succ,sumN_append]
    change _+ (if j≤n then oddLayerDrop s n else 0)=_
    rw [ih]
    by_cases h : j≤n
    · rw [if_pos h,max_eq_right h,max_eq_right (by omega),oddLayerDrop]
      have hdown := odd_row_height_step s n
      have hmon := odd_row_height_mono s j n h
      omega
    · rw [if_neg h,max_eq_left (by omega),max_eq_left (by omega)]
      simp

theorem signed_odd_row_layers (s : Nat) (d : Int) (h : d%2=1) :
    signedRowWeight (2*s+1) d =
      sumN (List.range (s+1)) (fun r=>if |d|≤2*(r:Int)+1 then oddLayerDrop s r else 0) := by
  have ha := odd_int_abs_formula d h
  rw [signed_row_odd_height s d h]
  let j := d.natAbs/2
  have hn : oddRowHeight s (max j (s+1))=0 := odd_row_height_outside _ _ (by omega)
  have he (r : Nat) : (|d|≤2*(r:Int)+1)↔j≤r := by change |d|≤2*(r:Int)+1 ↔ d.natAbs/2≤r; omega
  rw [show (fun r : Nat=>if |d|≤2*(r:Int)+1 then oddLayerDrop s r else 0) =
    (fun r : Nat=>if j≤r then oddLayerDrop s r else 0) by funext r; simp [he]]
  rw [odd_layer_telescope,hn,Nat.sub_zero]

private theorem weighted_sum_add {α : Type} (ls : List α) (f g : α→Nat) :
    sumN ls (fun x=>f x+g x)=sumN ls f+sumN ls g := by
  induction ls with
  | nil => simp [sumN]
  | cons a xs ih =>
    change f a+g a+sumN xs (fun x=>f x+g x)=f a+sumN xs f+(g a+sumN xs g)
    rw [ih]
    ac_rfl

private theorem weighted_sum_mul_left {α : Type} (ls : List α) (a : Nat) (f : α→Nat) :
    sumN ls (fun x=>a*f x)=a*sumN ls f := by
  induction ls with
  | nil => simp [sumN]
  | cons x xs ih =>
    change a*f x+sumN xs (fun x=>a*f x)=a*(f x+sumN xs f)
    rw [ih,Nat.mul_add]

private theorem weighted_sum_mul_right {α : Type} (ls : List α) (a : Nat) (f : α→Nat) :
    sumN ls (fun x=>f x*a)=sumN ls f*a := by
  simpa only [Nat.mul_comm] using weighted_sum_mul_left ls a f

private theorem weighted_sum_swap {α β : Type} (xs : List α) (ys : List β) (f : α→β→Nat) :
    sumN xs (fun x=>sumN ys (f x))=sumN ys (fun y=>sumN xs (fun x=>f x y)) := by
  induction xs with
  | nil =>
    change 0=sumN ys (fun _=>0)
    induction ys with
    | nil => rfl
    | cons y ys ih => change 0=0+sumN ys (fun _=>0); rw [zero_add]; exact ih
  | cons a xs ih =>
    change sumN ys (f a)+sumN xs (fun x=>sumN ys (f x))=
      sumN ys (fun y=>f a y+sumN xs (fun x=>f x y))
    rw [ih,weighted_sum_add]

def radiusFour (a b c d : Nat) (i : Fin 4) : Nat :=
  if i=0 then a else if i=1 then b else if i=2 then c else d

theorem radius_four_eq (a b c d : Nat) :
    radiusFour a b c d 0=a ∧ radiusFour a b c d 1=b ∧
    radiusFour a b c d 2=c ∧ radiusFour a b c d 3=d :=
  ⟨rfl,rfl,rfl,rfl⟩

private def layerAtom (s : Nat) (d : Int) (r : Nat) : Nat :=
  if |d|≤2*(r:Int)+1 then oddLayerDrop s r else 0

private def oneCompLine (m : Nat) (phase : Int) (δ : Fin 4→Int) (s : Fin 4→Nat) : Nat :=
  sumN (integerWindow (-(m:Int)) (2*m+1))
    (fun j=>evenRowWeight m (2*j+phase)*product4
      (fun i=>signedRowWeight (2*s i+1) (2*j+phase-δ i)))

private theorem one_comp_line_expand (m : Nat) (p : Int) (δ : Fin 4→Int) (s : Fin 4→Nat)
    (h : ∀ i, (p-δ i)%2=1) :
    oneCompLine m p δ s =
      sumN (List.range (s 0+1)) (fun a=>sumN (List.range (s 1+1)) (fun b=>
        sumN (List.range (s 2+1)) (fun c=>sumN (List.range (s 3+1)) (fun d=>
          (oddLayerDrop (s 0) a*oddLayerDrop (s 1) b*oddLayerDrop (s 2) c*oddLayerDrop (s 3) d)*
            oneCompBandMass m p δ (radiusFour a b c d))))) := by
  let xs := integerWindow (-(m:Int)) (2*m+1)
  let H := fun j : Int=>evenRowWeight m (2*j+p)
  let Q := fun j : Int=>fun i : Fin 4=>fun r : Nat=>layerAtom (s i) (2*j+p-δ i) r
  let R := fun i : Fin 4=>List.range (s i+1)
  have hrow (j : Int) (i : Fin 4) :
      signedRowWeight (2*s i+1) (2*j+p-δ i)=sumN (R i) (Q j i) := by
    have hh := h i
    exact signed_odd_row_layers _ _ (by omega)
  have he (j : Int) : H j*product4 (fun i=>signedRowWeight (2*s i+1) (2*j+p-δ i)) =
      sumN (R 0) (fun a=>sumN (R 1) (fun b=>sumN (R 2) (fun c=>sumN (R 3) (fun d=>
        H j*Q j 0 a*Q j 1 b*Q j 2 c*Q j 3 d)))) := by
    simp only [product4,hrow,weighted_sum_mul_left,weighted_sum_mul_right]
    ac_rfl
  change sumN xs (fun j=>H j*product4 _) = _
  rw [show (fun j=>H j*product4 (fun i=>signedRowWeight (2*s i+1) (2*j+p-δ i))) =
      (fun j=>sumN (R 0) (fun a=>sumN (R 1) (fun b=>sumN (R 2) (fun c=>sumN (R 3) (fun d=>
        H j*Q j 0 a*Q j 1 b*Q j 2 c*Q j 3 d))))) by funext j; exact he j]
  rw [weighted_sum_swap xs (R 0)]
  simp_rw [weighted_sum_swap xs (R 1),weighted_sum_swap xs (R 2),weighted_sum_swap xs (R 3)]
  apply congrArg (sumN (R 0)); funext a
  apply congrArg (sumN (R 1)); funext b
  apply congrArg (sumN (R 2)); funext c
  apply congrArg (sumN (R 3)); funext d
  unfold oneCompBandMass
  rw [←weighted_sum_mul_left]
  apply congrArg (sumN xs); funext j
  obtain ⟨h0,h1,h2,h3⟩ := radius_four_eq a b c d
  by_cases h : ∀ i, |2*j+p-δ i|≤2*(radiusFour a b c d i:Int)+1
  · have ha := h 0; have hb := h 1; have hc := h 2; have hd := h 3
    rw [h0] at ha; rw [h1] at hb; rw [h2] at hc; rw [h3] at hd
    simp only [Q,layerAtom,if_pos ha,if_pos hb,if_pos hc,if_pos hd,if_pos h,H]
    ac_rfl
  · push_neg at h
    obtain ⟨i,hi⟩ := h
    have hn : ¬∀ i, |2*j+p-δ i|≤2*(radiusFour a b c d i:Int)+1 := fun ht=>by have := ht i; omega
    simp only [if_neg hn,Nat.mul_zero]
    rcases finFour i with rfl|rfl|rfl|rfl
    · rw [h0] at hi; simp [Q,layerAtom,if_neg (by omega : ¬|2*j+p-δ 0|≤2*(a:Int)+1)]
    · rw [h1] at hi; simp [Q,layerAtom,if_neg (by omega : ¬|2*j+p-δ 1|≤2*(b:Int)+1)]
    · rw [h2] at hi; simp [Q,layerAtom,if_neg (by omega : ¬|2*j+p-δ 2|≤2*(c:Int)+1)]
    · rw [h3] at hi; simp [Q,layerAtom,if_neg (by omega : ¬|2*j+p-δ 3|≤2*(d:Int)+1)]

/-- Direct weighted line inequality for four odd binomial rows and one compensator. -/
theorem one_compensator_line (m : Nat) (hm : 0<m) (δ : Fin 4→Int) (s : Fin 4→Nat)
    (h : ∀ i, δ i%2=1) :
    oneCompLine m 0 δ s≤oneCompLine m 1 0 s := by
  rw [one_comp_line_expand m 0 δ s (by intro i; have := h i; omega),
      one_comp_line_expand m 1 0 s (by intro i; simp)]
  apply sumN_mono; intro a _
  apply sumN_mono; intro b _
  apply sumN_mono; intro c _
  apply sumN_mono; intro d _
  exact Nat.mul_le_mul_left _ (one_compensator_band m hm δ h _)

#print axioms signed_odd_row_layers
#print axioms one_compensator_line

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section
local instance : DecidableEq Counts := Classical.decEq _

theorem signed_row_symmetric (n : Nat) (d : Int) :
    signedRowWeight n (-d)=signedRowWeight n d := by
  unfold signedRowWeight
  rw [abs_neg]
  have hp : (-d)%2=d%2 := by omega
  rw [hp]
  split
  · rename_i h
    obtain ⟨hl,hu⟩ := abs_le.mp h.1
    have hh := h.2
    have hi : (((n:Int)+ -d)/2).toNat=n-(((n:Int)+d)/2).toNat := by omega
    rw [hi,choosePascal_symmetric _ _ (by omega)]
  · rfl

/-- Exact product in either tetrahedral basis, with support and parity checked per row. -/
theorem signed_tetra_row_product (xs : Cube) (w : Fin 256) (hw : tetraWords.contains w.val)
    (n : Fin 4→Nat) (hn : ∀ i, multiplicities xs (tetraProfile w.val i)=(n i:Int))
    (hout : ∀ p : Fin 8, bit w.val p.val=0 → multiplicities xs p=0)
    (t : Score) (ht : ∀ i, tetraTwiceCoord w.val t i%2=0) :
    fibre xs t=product4 (fun i=>signedRowWeight (n i) (tetraTwiceCoord w.val t i/2)) := by
  let k := fun i=>tetraTwiceCoord w.val t i/2
  let f := fun i=>signedRowWeight (n i) (k i)
  have he (d : Counts) (hd : admissible (multiplicities xs) d) (hm : moment d=t) :
      fibre xs t=product4 f := by
    have hzero (p : Fin 8) (hp : bit w.val p.val=0) :=
      admissible_off_support _ _ hd p (hout p hp)
    rw [←hm,tetra_fibre_weight xs w hw hout d hd]
    apply (product_on_tetra w hw _ (fun p hp=>by
      simp [selectedAt,hout p hp,hzero p hp,choosePascal_zero])).trans
    congr 1
    funext i
    have hq := tetra_twice_coord_moment w hw d hzero i
    rw [hm] at hq
    have hk : d (tetraProfile w.val i)=k i := by dsimp [k]; omega
    have hvalid := hd (tetraProfile w.val i)
    rw [hn i,hk] at hvalid
    simp [selectedAt,hn i,hk,f,signedRowWeight,hvalid]
  by_cases hh : ∀ i, |k i|≤(n i:Int) ∧ (k i)%2=(n i:Int)%2
  · let d := tetraLift w.val k
    have hd0 (p : Fin 8) (hp : bit w.val p.val=0) : d p=0 := tetraLift_off w hw _ p hp
    have hd1 (i : Fin 4) : d (tetraProfile w.val i)=k i := tetraLift_inside w hw _ i
    have had : admissible (multiplicities xs) d := by
      intro p
      rcases bits_range w.val p.val with ha|ha
      · simp [hd0 p ha,hout p ha]
      · obtain ⟨i,rfl⟩ := tetra_coord_complete w hw p ha
        rw [hd1,hn]
        exact hh i
    have hmd : moment d=t := by
      apply tetra_coord_injective w hw
      intro i
      rw [tetra_twice_coord_moment w hw d hd0,hd1]
      have hp := ht i
      dsimp [k]
      omega
    exact he d had hmd
  · have hprod : product4 f=0 := by
      have hh' : ∃ i, ¬(|k i|≤(n i:Int) ∧ (k i)%2=(n i:Int)%2) := not_forall.mp hh
      obtain ⟨i,hi⟩ := hh'
      have hf : f i=0 := if_neg hi
      rcases finFour i with rfl|rfl|rfl|rfl <;> simp [product4,hf]
    rw [hprod]
    by_contra hb
    obtain ⟨d,hd,hm⟩ := (signed_positive_iff xs t).mp (show 0<fibre xs t by omega)
    exact hb ((he d hd hm).trans hprod)

def compDeviation (p : Fin 8) (k : Int) : Counts := fun q=>if q=p then 2*k else 0

private theorem comp_deviation_value (p : Fin 8) (k : Int) : compDeviation p k p=2*k := by
  simp [compDeviation]

private theorem comp_deviation_injective (p : Fin 8) : Function.Injective (compDeviation p) := by
  intro u v h
  have hh := congrFun h p
  rw [comp_deviation_value,comp_deviation_value] at hh
  omega

private theorem comp_choices_mapped (b : Cube) (p : Fin 8) (m : Nat)
    (hn : multiplicities b p=2*(m:Int))
    (hout : ∀ q≠p, multiplicities b q=0) (d : Counts) :
    d∈uniqueSupport (choiceDeviations b) ↔
      d∈(integerWindow (-(m:Int)) (2*m+1)).map (compDeviation p) := by
  rw [mem_uniqueSupport,labelled_occupation_admissible]
  constructor
  · intro hd
    have hl := (hd p).1
    have hh := (hd p).2
    rw [hn] at hl hh
    let k := d p/2
    have h2 : d p=2*k := by unfold k; omega
    have he : compDeviation p k=d := by
      funext q
      by_cases hp : q=p
      · subst q; rw [comp_deviation_value,h2]
      · simp [compDeviation,hp,admissible_off_support _ _ hd q (hout q hp)]
    refine List.mem_map.mpr ⟨k,?_,he⟩
    rw [mem_integer_window]
    obtain ⟨ha,hb⟩ := abs_le.mp hl
    omega
  · intro hd
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hd
    obtain ⟨hl,hu⟩ := (mem_integer_window _ _ _).mp hk
    intro q
    by_cases h : q=p
    · subst q
      rw [comp_deviation_value,hn]
      exact ⟨abs_le.mpr ⟨by omega,by omega⟩,by omega⟩
    · simp [compDeviation,h,hout q h]

private theorem comp_choice_weight (b : Cube) (p : Fin 8) (m : Nat)
    (hn : multiplicities b p=2*(m:Int))
    (hout : ∀ q≠p, multiplicities b q=0)
    (k : Int) (hk : k∈integerWindow (-(m:Int)) (2*m+1)) :
    listMultiplicity (choiceDeviations b) (compDeviation p k)=evenRowWeight m k := by
  have hmem := (comp_choices_mapped b p m hn hout _).mpr (List.mem_map.mpr ⟨k,hk,rfl⟩)
  have hd := (labelled_occupation_admissible _ _).mp ((mem_uniqueSupport _ _).mp hmem)
  have hh := occupationCount_binomial b (compDeviation p k) hd
  change listMultiplicity (choiceDeviations b) (compDeviation p k)=_ at hh
  rw [hh]
  obtain ⟨hl,hu⟩ := (mem_integer_window _ _ _).mp hk
  let f := fun q=>choosePascal (multiplicities b q).toNat (selectedAt b (compDeviation p k) q)
  have hp : f p=evenRowWeight m k := by
    have hK : |k|≤(m:Int) := abs_le.mpr ⟨by omega,by omega⟩
    have he : ((2*(m:Int)+2*k)/2).toNat=((m:Int)+k).toNat := by congr 1; omega
    have hN : (2*(m:Int)).toNat=2*m := by omega
    simp [f,selectedAt,hn,comp_deviation_value,evenRowWeight,hK,hN,he]
  have hoff (q : Fin 8) (hq : q≠p) : f q=1 := by
    simp [f,hout q hq,selectedAt,compDeviation,hq,choosePascal_zero]
  change product8 f=_
  rcases finEight p with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [product8,hp,hoff]

theorem single_compensator_convolution (a b : Cube) (p : Fin 8) (m : Nat)
    (hn : multiplicities b p=2*(m:Int)) (hout : ∀ q≠p, multiplicities b q=0) (t : Score) :
    fibre (b++a) t=sumN (integerWindow (-(m:Int)) (2*m+1))
      (fun k=>evenRowWeight m k*fibre a (t-moment (compDeviation p k))) := by
  simp only [fibre,List.map_append,signed_append_shift,shiftSum_choiceScores,
    ←score_choice_is_moment,sumN_map]
  rw [sumN_by_uniqueSupport (choiceDeviations b)]
  let xs := uniqueSupport (choiceDeviations b)
  let ks := integerWindow (-(m:Int)) (2*m+1)
  let ys := ks.map (compDeviation p)
  let f := fun d=>listMultiplicity (choiceDeviations b) d*signed (a.map cubeScore) (t-moment d)
  have hy : ys.Nodup := window_map_nodup _ (comp_deviation_injective p) _ (integer_window_nodup _ _)
  have hsame : sumN xs f=sumN ys f := by
    apply Nat.le_antisymm
    · exact sumN_nonzero_le _ _ _ _ (nodup_uniqueSupport _) (fun d hd _=>
        ⟨(comp_choices_mapped b p m hn hout d).mp hd,Nat.le_refl _⟩)
    · exact sumN_nonzero_le _ _ _ _ hy (fun d hd _=>
        ⟨(comp_choices_mapped b p m hn hout d).mpr hd,Nat.le_refl _⟩)
  change sumN xs f=_
  rw [hsame,show ys=ks.map (compDeviation p) from rfl,sumN_map]
  apply Nat.le_antisymm <;> apply sumN_mono <;> intro k hk <;>
    simp [f,comp_choice_weight b p m hn hout k hk]

#print axioms signed_tetra_row_product
#print axioms single_compensator_convolution

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

private theorem comp_moment_scale (p : Fin 8) (k : Int) :
    moment (compDeviation p k)=fun j=>2*k*cubeScore p j := by
  funext j
  have he (q : Fin 8) : compDeviation p k q=(2*k)*unitProfile p q := by
    by_cases h : q=p <;> simp [compDeviation,unitProfile,h]
  rcases finFour j with rfl|rfl|rfl|rfl <;>
    norm_num [moment,cubeScore,he,Int.mul_add]

theorem tetra_twice_coord_scale (w : Nat) (k : Int) (t : Score) (i : Fin 4) :
    tetraTwiceCoord w (fun j=>k*t j) i=k*tetraTwiceCoord w t i := by
  by_cases hw : w=105 <;> rcases finFour i with rfl|rfl|rfl|rfl <;>
    norm_num [tetraTwiceCoord,hw,Int.mul_add,Int.mul_sub,Int.mul_neg,Int.neg_mul] <;> grind

private def compSign (j i : Fin 4) : Int := if j=i then -1 else 1

set_option maxRecDepth 8192 in
theorem comp_coordinate_table : ∀ side : Bool, ∀ j i : Fin 4,
    let w := if side then 105 else 150
    tetraTwiceCoord w (cubeScore (singletonOpposite w j)) i=compSign j i := by decide

theorem comp_moment_coords (w : Fin 256) (hw : tetraWords.contains w.val)
    (j i : Fin 4) (k : Int) :
    tetraTwiceCoord w.val (moment (compDeviation (singletonOpposite w.val j) k)) i=2*k*compSign j i := by
  rw [comp_moment_scale,tetra_twice_coord_scale]
  congr 1
  rcases tetra_mask_cases w hw with h|h
  · rw [h]; exact comp_coordinate_table true j i
  · rw [h]; exact comp_coordinate_table false j i

theorem signed_row_wrong_phase (s : Nat) (d : Int) (h : d%2≠1) :
    signedRowWeight (2*s+1) d=0 := by
  unfold signedRowWeight
  exact if_neg (by intro hp; have hh := hp.2; omega)

private theorem sumN_one_parity (m : Nat) (p : Int) (hp : p=0 ∨ p=1) (f : Int→Nat)
    (hf : ∀ j, f j≠0→|j|≤(m:Int) ∧ j%2=p) :
    sumN (integerWindow (-(m:Int)) (2*m+1)) f=
    sumN (integerWindow (-(m:Int)) (2*m+1)) (fun j=>f (2*j+p)) := by
  let xs := integerWindow (-(m:Int)) (2*m+1)
  let g := fun j : Int=>2*j+p
  let ys := xs.map g
  have hi : Function.Injective g := by intro a b h; dsimp [g] at h; omega
  have hx := integer_window_nodup (-(m:Int)) (2*m+1)
  have hy : ys.Nodup := window_map_nodup _ hi _ hx
  have hr : sumN xs f=sumN ys f := by
    apply Nat.le_antisymm
    · apply sumN_nonzero_le _ _ _ _ hx
      intro t ht hn
      obtain ⟨hl,hu⟩ := (mem_integer_window _ _ _).mp ht
      obtain ⟨hm,hpar⟩ := hf t hn
      refine ⟨List.mem_map.mpr ⟨(t-p)/2,?_,by dsimp [g]; omega⟩,le_rfl⟩
      change (t-p)/2∈integerWindow (-(m:Int)) (2*m+1)
      rw [mem_integer_window]
      rcases hp with h|h <;> omega
    · apply sumN_nonzero_le _ _ _ _ hy
      intro j _ hj
      obtain ⟨⟨hl,hu⟩,_⟩ := And.intro (abs_le.mp (hf j hj).1) (hf j hj).2
      refine ⟨(mem_integer_window _ _ _).mpr ⟨by omega,by omega⟩,le_rfl⟩
  rw [hr,show ys=xs.map g from rfl,sumN_map]

private theorem one_comp_fibre_line (a b : Cube) (w : Fin 256) (hw : tetraWords.contains w.val)
    (j : Fin 4) (m : Nat) (s : Fin 4→Nat)
    (ha : ∀ i, multiplicities a (tetraProfile w.val i)=((2*s i+1:Nat):Int))
    (hao : ∀ q : Fin 8, bit w.val q.val=0 → multiplicities a q=0)
    (hb : multiplicities b (singletonOpposite w.val j)=2*(m:Int))
    (hbo : ∀ q≠singletonOpposite w.val j, multiplicities b q=0)
    (t : Score) (ht : ∀ i, tetraTwiceCoord w.val t i%2=0)
    (p : Int) (hp : p=0 ∨ p=1)
    (hpar : ∀ i, (p-compSign j i*(tetraTwiceCoord w.val t i/2))%2=1) :
    fibre (b++a) t=oneCompLine m p
      (fun i=>compSign j i*(tetraTwiceCoord w.val t i/2)) s := by
  let δ := fun i=>compSign j i*(tetraTwiceCoord w.val t i/2)
  let f := fun k : Int=>evenRowWeight m k*product4 (fun i=>signedRowWeight (2*s i+1) (k-δ i))
  have hrepr (k : Int) : fibre a (t-moment (compDeviation (singletonOpposite w.val j) k)) =
      product4 (fun i=>signedRowWeight (2*s i+1) (k-δ i)) := by
    have hc (i : Fin 4) : tetraTwiceCoord w.val
          (t-moment (compDeviation (singletonOpposite w.val j) k)) i =
        tetraTwiceCoord w.val t i-2*k*compSign j i := by
      rw [tetra_twice_coord_sub,comp_moment_coords w hw]
    have h2 (i : Fin 4) : tetraTwiceCoord w.val
          (t-moment (compDeviation (singletonOpposite w.val j) k)) i%2=0 := by
      have hh := ht i
      rw [hc]
      by_cases hi : j=i <;> simp [compSign,hi] <;> omega
    rw [signed_tetra_row_product a w hw _ ha hao _ h2]
    congr 1
    funext i
    rw [hc]
    have hh := ht i
    by_cases hi : j=i
    · have he : (tetraTwiceCoord w.val t i-2*k*compSign j i)/2=k-δ i := by
        dsimp [δ]
        rw [compSign,if_pos hi]
        omega
      rw [he]
    · have he : (tetraTwiceCoord w.val t i-2*k*compSign j i)/2= -(k-δ i) := by
        dsimp [δ]
        rw [compSign,if_neg hi]
        omega
      rw [he,signed_row_symmetric]
  rw [single_compensator_convolution a b _ m hb hbo]
  simp only [hrepr]
  change sumN _ f=_
  unfold oneCompLine
  apply sumN_one_parity m p hp f
  intro k hk
  have hwgt : evenRowWeight m k≠0 := by
    intro h; exact hk (by simp [f,h])
  have haBound : |k|≤(m:Int) := by
    by_contra hn
    exact hwgt (if_neg hn)
  refine ⟨haBound,?_⟩
  by_contra hn
  have hp0 := hpar 0
  have hb : (k-δ 0)%2≠1 := by
    change (p-δ 0)%2=1 at hp0
    rcases hp with h|h <;> omega
  apply hk
  simp [f,product4,signed_row_wrong_phase _ _ hb]

/-- One compensator of arbitrary positive even size against arbitrary odd tetrahedral rows. -/
theorem one_compensator_fibre (a b : Cube) (w : Fin 256) (hw : tetraWords.contains w.val)
    (j : Fin 4) (m : Nat) (hm : 0<m) (s : Fin 4→Nat)
    (ha : ∀ i, multiplicities a (tetraProfile w.val i)=((2*s i+1:Nat):Int))
    (hao : ∀ q : Fin 8, bit w.val q.val=0 → multiplicities a q=0)
    (hb : multiplicities b (singletonOpposite w.val j)=2*(m:Int))
    (hbo : ∀ q≠singletonOpposite w.val j, multiplicities b q=0)
    (x y z : Int) (hodd : (x+y+z)%2=1) :
    fibre (b++a) (doubledTarget x y z)≤fibre (b++a) 0 := by
  let t := doubledTarget x y z
  let δ := fun i=>compSign j i*(tetraTwiceCoord w.val t i/2)
  have ht (i : Fin 4) : tetraTwiceCoord w.val t i%4=2 := tetra_odd_target_phase w hw x y z hodd i
  have hδ (i : Fin 4) : δ i%2=1 := by
    have hh := ht i
    dsimp [δ]
    by_cases he : j=i
    · rw [compSign,if_pos he]
      omega
    · rw [compSign,if_neg he]
      omega
  have hp0 (i : Fin 4) : tetraTwiceCoord w.val t i%2=0 := by have := ht i; omega
  have htarget := one_comp_fibre_line a b w hw j m s ha hao hb hbo t hp0 0
    (Or.inl rfl) (by intro i; change (0-δ i)%2=1; have := hδ i; omega)
  have hcentre := one_comp_fibre_line a b w hw j m s ha hao hb hbo 0
    (by intro i; rw [tetra_twice_coord_zero]; decide) 1 (Or.inr rfl)
    (by intro i; simp [tetra_twice_coord_zero])
  have hzero : (fun i=>compSign j i*(tetraTwiceCoord w.val 0 i/2))=0 := by
    funext i
    simp [tetra_twice_coord_zero]
  rw [hzero] at hcentre
  rw [htarget,hcentre]
  exact one_compensator_line m hm δ s hδ

#print axioms one_compensator_fibre

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

private def extraCompMask (w : Nat) (i : Fin 4) : Nat := w+2^(singletonOpposite w i).val

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem k2_residual_shape_certificate :
    residualK2Pairs.all (fun (s,w)=>decide
      (tetraWords.contains w=true ∧ (s=w ∨ ∃ i : Fin 4, s=extraCompMask w i)))=true := by decide

private theorem k2_comp_mask_bits (w : Fin 256) (hw : tetraWords.contains w.val)
    (i : Fin 4) (q : Fin 8) :
    bit (extraCompMask w.val i) q.val=(if q=singletonOpposite w.val i then 1 else bit w.val q.val) := by
  rcases tetra_mask_cases w hw with h|h
  · rw [h]; exact (by decide : ∀ i : Fin 4, ∀ q : Fin 8,
      bit (extraCompMask 105 i) q.val=(if q=singletonOpposite 105 i then 1 else bit 105 q.val)) i q
  · rw [h]; exact (by decide : ∀ i : Fin 4, ∀ q : Fin 8,
      bit (extraCompMask 150 i) q.val=(if q=singletonOpposite 150 i then 1 else bit 150 q.val)) i q

theorem k2_opp_bit (w : Fin 256) (hw : tetraWords.contains w.val) (i : Fin 4) :
    bit w.val (singletonOpposite w.val i).val=0 := by
  rcases tetra_mask_cases w hw with h|h
  · rw [h]; exact (by decide : ∀ i : Fin 4, bit 105 (singletonOpposite 105 i).val=0) i
  · rw [h]; exact (by decide : ∀ i : Fin 4, bit 150 (singletonOpposite 150 i).val=0) i

theorem zero_multiplicity_of_mask_zero (xs : Cube) (p : Fin 8)
    (hp : bit (cfSupportMask (multiplicities xs)) p.val=0) : multiplicities xs p=0 := by
  have hh := cf_support_mask_at (multiplicities xs) p
  rw [hp] at hh
  have hn := multiplicities_nonneg xs p
  split at hh <;> omega

set_option maxHeartbeats 4000000 in
/-- K2's exact audited residual domain. The ten catalogue pairs include two
tetrahedral supports whose odd words make their centres inaccessible. -/
theorem cf3_k2_residual (xs : Cube) (x y z : Int)
    (hs : supportCount (cfSupportMask (multiplicities xs))≤5)
    (hwz : parityBits (multiplicities xs)≠0) (hside : hasFullTetraSide xs)
    (ho : (x+y+z)%2=1) (hc : 0<fibre xs 0) :
    fibre xs (doubledTarget x y z)≤fibre xs 0 := by
  let s := cfSupportMask (multiplicities xs)
  let w : Fin 256 := ⟨parityBits (multiplicities xs),parityBits_lt _⟩
  have hne : xs≠[] := by
    intro hnil
    subst xs
    exact hwz (by decide)
  have hm : (s,w.val)∈auditedCF3Pairs := (cf_real_input_audit xs hne hc).1
  have hfull : fullSideMask s=true := (cf3_full_side_mask_iff xs).mpr hside
  have hmem : (s,w.val)∈residualK2Pairs := by
    refine List.mem_filter.mpr ⟨hm,?_⟩
    change ((auditedCF3Cases s w.val)[2]?.getD false && fullSideMask s)=true
    have hsw : supportCount s≤5 := hs
    have hwzero : w.val≠0 := hwz
    simp [auditedCF3Cases,hsw,hwzero,hfull]
  have hshape : tetraWords.contains w.val=true ∧ (s=w.val ∨ ∃ i : Fin 4, s=extraCompMask w.val i) :=
    of_decide_eq_true (List.all_eq_true.mp k2_residual_shape_certificate _ hmem)
  obtain ⟨hw,hcases⟩ := hshape
  rcases hcases with he | ⟨j,hj⟩
  · have hout (p : Fin 8) (hp : bit w.val p.val=0) : multiplicities xs p=0 := by
      apply zero_multiplicity_of_mask_zero
      change bit s p.val=0
      rwa [he]
    exact even_multiplicities_centre xs (tetra_centre_all_even xs w hw hout hc) _
  let f := fun p : Fin 8=>decide (bit w.val p.val=1)
  let a := xs.filter f
  let b := xs.filter (!f ·)
  let q := singletonOpposite w.val j
  have hp := List.filter_append_perm f xs
  have hperm : (b++a).Perm xs := (List.perm_append_comm : (b++a).Perm (a++b)).trans hp
  have hA (p : Fin 8) : multiplicities a p=if bit w.val p.val=1 then multiplicities xs p else 0 := by
    simpa [a,f] using filter_multiplicities xs f p
  have hB (p : Fin 8) : multiplicities b p=if bit w.val p.val=1 then 0 else multiplicities xs p := by
    rw [show b=xs.filter (!f ·) from rfl,filter_multiplicities]
    by_cases h : bit w.val p.val=1 <;> simp [f,h]
  have hwPar (p : Fin 8) : multiplicities xs p%2=(bit w.val p.val:Int) := (parityBits_at _ p).symm
  have hq : bit w.val q.val=0 := k2_opp_bit w hw j
  have hNq : multiplicities b q=multiplicities xs q := by rw [hB,if_neg (by omega)]
  have hsfull : bit s q.val=1 := by rw [hj,k2_comp_mask_bits w hw]; simp [q]
  have hNpos : 0<multiplicities xs q := by
    have hh := cf_support_mask_at (multiplicities xs) q
    change (bit s q.val:Int)=_ at hh
    rw [hsfull] at hh
    split at hh <;> omega
  let m := (multiplicities xs q/2).toNat
  have hqEven : multiplicities xs q%2=0 := by rw [hwPar,hq]; rfl
  have hm : 0<m := by dsimp [m]; omega
  have hBq : multiplicities b q=2*(m:Int) := by rw [hNq]; dsimp [m]; omega
  have hBout (p : Fin 8) (hp : p≠q) : multiplicities b p=0 := by
    rw [hB]
    split
    · rfl
    · rename_i h
      have hh := bits_range w.val p.val
      apply zero_multiplicity_of_mask_zero
      change bit s p.val=0
      rw [hj,k2_comp_mask_bits w hw,if_neg hp]
      omega
  have hAout (p : Fin 8) (hp : bit w.val p.val=0) : multiplicities a p=0 := by
    rw [hA,if_neg (by omega)]
  let n := fun i=>((multiplicities a (tetraProfile w.val i))/2).toNat
  have hAodd (i : Fin 4) : multiplicities a (tetraProfile w.val i)=((2*n i+1:Nat):Int) := by
    have hwf := tetraProfile_inside w hw i
    have ha := hA (tetraProfile w.val i)
    rw [if_pos hwf] at ha
    have hh := hwPar (tetraProfile w.val i)
    rw [hwf] at hh
    have hn := multiplicities_nonneg a (tetraProfile w.val i)
    dsimp [n]
    omega
  have hc' := one_compensator_fibre a b w hw j m hm n hAodd hAout hBq hBout x y z ho
  simpa only [fibre,signed_perm (hperm.map cubeScore)] using hc'

/-- F-d with singleton odd groups is an instance of F-c, regardless of which even profiles occur. -/
theorem cf3_fd_singletons (xs : Cube) (t : Score) (ht : t 3=0)
    (hc : 0<fibre xs 0)
    (w : Fin 256) (hw : tetraWords.contains w.val)
    (hs : ∀ p : Fin 8, bit w.val p.val=1 → multiplicities xs p=1)
    (he : ∀ p : Fin 8, bit w.val p.val=0 → multiplicities xs p%2=0) :
    fibre xs t≤fibre xs 0 := by
  let f := fun p : Fin 8=>decide (bit w.val p.val=1)
  let a := xs.filter f
  let b := xs.filter (!f ·)
  have hp : (a++b).Perm xs := List.filter_append_perm f xs
  have hf (v : Score) : fibre (a++b) v=fibre xs v := signed_perm (hp.map cubeScore) v
  have ha (p : Fin 8) : multiplicities a p=(bit w.val p.val:Int) := by
    change multiplicities (xs.filter f) p=_
    rw [filter_multiplicities]
    rcases bits_range w.val p.val with h|h <;> simp [f,h,hs p]
  have hb (p : Fin 8) : multiplicities b p=if bit w.val p.val=1 then 0 else multiplicities xs p := by
    change multiplicities (xs.filter (!f ·)) p=_
    rw [filter_multiplicities]
    by_cases h : bit w.val p.val=1 <;> simp [f,h]
  let w' : Fin 256 := if w.val=105 then ⟨150,by decide⟩ else ⟨105,by decide⟩
  have hw' : tetraWords.contains w'.val := by
    by_cases h : w.val=105
    · dsimp only [w']; rw [if_pos h]; decide
    · dsimp only [w']; rw [if_neg h]; decide
  have hcomp (p : Fin 8) : bit w.val p.val+bit w'.val p.val=1 := by
    rcases tetra_mask_cases w hw with h|h
    · simpa [w',h] using complementary_tetra_word p
    · have hnot : w.val≠105 := by omega
      dsimp only [w']; rw [if_neg hnot,h]
      exact (Nat.add_comm _ _).trans (complementary_tetra_word p)
  have ha' (p : Fin 8) : multiplicities a p=1-(bit w'.val p.val:Int) := by
    have hh := hcomp p
    have ha1 := ha p
    omega
  have hb' (p : Fin 8) : multiplicities b p%2=0 := by
    rcases bits_range w.val p.val with h|h
    · simpa [hb,h] using he p h
    · rw [hb,if_pos h]; rfl
  have hbo (p : Fin 8) (h : bit w'.val p.val=0) : multiplicities b p=0 := by
    have hh := hcomp p
    rw [hb,if_pos (by omega)]
  rw [←hf t,←hf 0]
  exact singleton_fc_centre a b w' hw' ha' hb' hbo t ht (by rwa [hf])

#print axioms k2_residual_shape_certificate
#print axioms cf3_k2_residual
#print axioms cf3_fd_singletons

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

/-- K2 is discharged, and only charged targets in the remaining F-d and F-e
branches are needed. F-d does not require the singleton case. -/
theorem cf3_from_fd_fe (x y z : Int)
    (fd : ∀ ns : Cube, 5<supportCount (cfSupportMask (multiplicities ns)) →
      supportCount (cfSupportMask (multiplicities ns))<8 →
      tetraWords.contains (parityBits (multiplicities ns)) →
      (∃ p : Fin 8, bit (parityBits (multiplicities ns)) p.val=1 ∧ 1<multiplicities ns p) →
      charged (multiplicities ns) x y z →
      (x+y+z)%2=1 → 0<fibre ns 0 → fibre ns (doubledTarget x y z)≤fibre ns 0)
    (fe : ∀ ns : Cube, 5<supportCount (cfSupportMask (multiplicities ns)) →
      supportCount (cfSupportMask (multiplicities ns))<8 →
      tetraWords.contains (parityBits (multiplicities ns))=false →
      parityBits (multiplicities ns)≠0 → hasFullTetraSide ns →
      (let s := cfSupportMask (multiplicities ns)
       sideCount s 105=2 ∨ sideCount s 105=3 ∨ sideCount s 150=2 ∨ sideCount s 150=3) →
      charged (multiplicities ns) x y z →
      (x+y+z)%2=1 → 0<fibre ns 0 → fibre ns (doubledTarget x y z)≤fibre ns 0)
    (xs : Cube) (hc : 0<fibre xs 0) : fibre xs (doubledTarget x y z)≤fibre xs 0 := by
  apply cf3_from_incomplete_cases x y z _ _ _ xs hc
  · intro ns hs hz hf ho h0
    exact cf3_k2_residual ns x y z hs hz hf ho h0
  · intro ns hlo hhi hw ho hc
    by_cases hch : charged (multiplicities ns) x y z
    · let w : Fin 256 := ⟨parityBits (multiplicities ns),parityBits_lt _⟩
      by_cases hwit : ∃ p : Fin 8, bit w.val p.val=1 ∧ 1<multiplicities ns p
      · exact fd ns hlo hhi hw hwit hch ho hc
      · have hsingle (p : Fin 8) (hp : bit w.val p.val=1) : multiplicities ns p=1 := by
          have hpar := parityBits_at (multiplicities ns) p
          change (bit w.val p.val:Int)=_ at hpar
          rw [hp] at hpar
          have hnon := multiplicities_nonneg ns p
          have hlt : ¬1<multiplicities ns p := fun h=>hwit ⟨p,hp,h⟩
          omega
        have heven (p : Fin 8) (hp : bit w.val p.val=0) : multiplicities ns p%2=0 := by
          have hpar := parityBits_at (multiplicities ns) p
          change (bit w.val p.val:Int)=_ at hpar
          rw [hp] at hpar
          exact hpar.symm
        exact cf3_fd_singletons ns (doubledTarget x y z) rfl hc w hw hsingle heven
    · exact Nat.le_of_lt (strict_if_no_loaded_tetra ns x y z (by omega) hch hc)
  · intro ns hlo hhi hw hne hfull hs ho hc
    by_cases hch : charged (multiplicities ns) x y z
    · exact fe ns hlo hhi hw hne hfull hs hch ho hc
    · exact Nat.le_of_lt (strict_if_no_loaded_tetra ns x y z (by omega) hch hc)

#print axioms cf3_from_fd_fe

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section
local instance : DecidableEq Score := Classical.decEq _

/-- Coordinate permutations fix the fourth, cardinality coordinate. -/
def cubeAxis (g : Fin 6) (i : Fin 4) : Fin 4 :=
  let axes : List (List (Fin 4)) :=
    [[0,1,2,3],[0,2,1,3],[1,0,2,3],[1,2,0,3],[2,0,1,3],[2,1,0,3]]
  ((axes[g.val]?.getD [0,1,2,3])[i.val]?).getD 3

def permutedCubeBit (g : Fin 6) (flip p : Fin 8) (i : Fin 4) : Nat :=
  (bit p.val (cubeAxis g i).val+bit flip.val i.val)%2

def symCube (g : Fin 6) (flip p : Fin 8) : Fin 8 :=
  ⟨permutedCubeBit g flip p 0+2*permutedCubeBit g flip p 1+
    4*permutedCubeBit g flip p 2,by
    unfold permutedCubeBit
    omega⟩

def symScore (g : Fin 6) (flip : Fin 8) (t : Score) (i : Fin 4) : Int :=
  if i=3 then t 3
  else if bit flip.val i.val=0 then t (cubeAxis g i) else t 3-t (cubeAxis g i)

private theorem sym_score_add (g : Fin 6) (flip : Fin 8) (a b : Score) :
    symScore g flip (a+b)=symScore g flip a+symScore g flip b := by
  funext i
  by_cases h : i=3 <;> by_cases hf : bit flip.val i.val=0 <;>
    simp [symScore,h,hf,Pi.add_apply] <;> omega

private theorem sym_score_sub (g : Fin 6) (flip : Fin 8) (a b : Score) :
    symScore g flip (a-b)=symScore g flip a-symScore g flip b := by
  funext i
  by_cases h : i=3 <;> by_cases hf : bit flip.val i.val=0 <;>
    simp [symScore,h,hf,Pi.sub_apply] <;> omega

private theorem sym_score_injective (g : Fin 6) (flip : Fin 8) :
    Function.Injective (symScore g flip) := by
  intro a b h
  have hc : a 3=b 3 := by simpa [symScore] using congrFun h 3
  funext j
  by_cases hj : j=3
  · simpa [hj] using hc
  · obtain ⟨i,hi,hij⟩ := (by decide : ∀ g : Fin 6, ∀ j : Fin 4,
      j≠3 → ∃ i : Fin 4, i≠3 ∧ cubeAxis g i=j) g j hj
    have hh := congrFun h i
    by_cases hf : bit flip.val i.val=0 <;> simp [symScore,hi,hf,hij] at hh <;> omega

set_option maxRecDepth 8192 in
private theorem sym_cube_score_table :
    ∀ g : Fin 6, ∀ flip p : Fin 8, ∀ i : Fin 4,
      cubeScore (symCube g flip p) i=symScore g flip (cubeScore p) i := by decide

private theorem sym_signed (g : Fin 6) (flip : Fin 8) (xs : List Score) (t : Score) :
    signed (xs.map (symScore g flip)) (symScore g flip t)=signed xs t := by
  induction xs generalizing t with
  | nil =>
    have hzero : symScore g flip 0=0 := by
      funext i
      simp [symScore]
    have he : symScore g flip t=0 ↔ t=0 := by
      constructor
      · intro hh; exact sym_score_injective g flip (hh.trans hzero.symm)
      · intro hh; rw [hh,hzero]
    simp [signed,he]
  | cons a xs ih =>
    simp only [List.map_cons,signed,←sym_score_add,←sym_score_sub,ih]

/-- Every checked cube symmetry transports the full labelled fibre and fixes cardinality. -/
theorem cf3_cube_symmetry (xs : Cube) (g : Fin 6) (flip : Fin 8) (t : Score) :
    fibre (xs.map (symCube g flip)) (symScore g flip t)=fibre xs t ∧
      symScore g flip t 3=t 3 := by
  have he (p : Fin 8) : cubeScore (symCube g flip p)=symScore g flip (cubeScore p) :=
    funext (sym_cube_score_table g flip p)
  constructor
  · have hm : (xs.map (symCube g flip)).map cubeScore=(xs.map cubeScore).map (symScore g flip) := by
      simp only [List.map_map,Function.comp_def,he]
    rw [fibre,fibre,hm,sym_signed]
  · simp [symScore]

structure FeOrbitRow where
  source : Nat×Nat
  representative : Nat×Nat
  permutation : Fin 6
  reflection : Fin 8

def feOrbitTable : List FeOrbitRow :=
  [
    ⟨(125,85),(111,15),3,0⟩,
    ⟨(127,85),(127,15),3,0⟩,
    ⟨(215,85),(111,15),3,1⟩,
    ⟨(223,85),(127,15),3,1⟩,
    ⟨(247,85),(127,15),3,2⟩,
    ⟨(253,85),(127,15),3,3⟩,
    ⟨(190,170),(111,15),3,4⟩,
    ⟨(191,170),(127,15),3,4⟩,
    ⟨(235,170),(111,15),3,5⟩,
    ⟨(239,170),(127,15),3,5⟩,
    ⟨(251,170),(127,15),3,6⟩,
    ⟨(254,170),(127,15),3,7⟩,
    ⟨(123,51),(111,15),1,0⟩,
    ⟨(127,51),(127,15),1,0⟩,
    ⟨(183,51),(111,15),1,1⟩,
    ⟨(191,51),(127,15),1,1⟩,
    ⟨(247,51),(127,15),1,2⟩,
    ⟨(251,51),(127,15),1,3⟩,
    ⟨(222,204),(111,15),1,4⟩,
    ⟨(223,204),(127,15),1,4⟩,
    ⟨(237,204),(111,15),1,5⟩,
    ⟨(239,204),(127,15),1,5⟩,
    ⟨(253,204),(127,15),1,6⟩,
    ⟨(254,204),(127,15),1,7⟩,
    ⟨(111,15),(111,15),0,0⟩,
    ⟨(127,15),(127,15),0,0⟩,
    ⟨(159,15),(111,15),0,1⟩,
    ⟨(191,15),(127,15),0,1⟩,
    ⟨(223,15),(127,15),0,2⟩,
    ⟨(239,15),(127,15),0,3⟩,
    ⟨(246,240),(111,15),0,4⟩,
    ⟨(247,240),(127,15),0,4⟩,
    ⟨(249,240),(111,15),0,5⟩,
    ⟨(251,240),(127,15),0,5⟩,
    ⟨(253,240),(127,15),0,6⟩,
    ⟨(254,240),(127,15),0,7⟩,
    ⟨(159,153),(111,102),0,1⟩,
    ⟨(191,153),(127,60),4,2⟩,
    ⟨(223,153),(127,60),4,4⟩,
    ⟨(249,153),(111,102),0,5⟩,
    ⟨(251,153),(127,60),4,3⟩,
    ⟨(253,153),(127,60),4,5⟩,
    ⟨(111,102),(111,102),0,0⟩,
    ⟨(127,102),(127,60),4,0⟩,
    ⟨(239,102),(127,60),4,6⟩,
    ⟨(246,102),(111,102),0,4⟩,
    ⟨(247,102),(127,60),4,1⟩,
    ⟨(254,102),(127,60),4,7⟩,
    ⟨(183,165),(111,102),1,1⟩,
    ⟨(191,165),(127,60),2,2⟩,
    ⟨(237,165),(111,102),1,5⟩,
    ⟨(239,165),(127,60),2,3⟩,
    ⟨(247,165),(127,60),2,4⟩,
    ⟨(253,165),(127,60),2,5⟩,
    ⟨(123,90),(111,102),1,0⟩,
    ⟨(127,90),(127,60),2,0⟩,
    ⟨(222,90),(111,102),1,4⟩,
    ⟨(223,90),(127,60),2,1⟩,
    ⟨(251,90),(127,60),2,6⟩,
    ⟨(254,90),(127,60),2,7⟩,
    ⟨(215,195),(111,102),3,1⟩,
    ⟨(223,195),(127,60),0,2⟩,
    ⟨(235,195),(111,102),3,5⟩,
    ⟨(239,195),(127,60),0,3⟩,
    ⟨(247,195),(127,60),0,4⟩,
    ⟨(251,195),(127,60),0,5⟩,
    ⟨(125,60),(111,102),3,0⟩,
    ⟨(127,60),(127,60),0,0⟩,
    ⟨(190,60),(111,102),3,4⟩,
    ⟨(191,60),(127,60),0,1⟩,
    ⟨(253,60),(127,60),0,6⟩,
    ⟨(254,60),(127,60),0,7⟩
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem cf3_fe_orbit_certificate :
    feOrbitTable.map FeOrbitRow.source=residualFePairs ∧
    feOrbitTable.all (fun r=>decide (∀ p : Fin 8,
      let q := symCube r.permutation r.reflection p
      bit r.source.1 p.val=bit r.representative.1 q.val ∧
      bit r.source.2 p.val=bit r.representative.2 q.val))=true ∧
    ([(111,15),(111,102),(127,15),(127,60)].map (fun c=>
      feOrbitTable.countP (fun r=>decide (r.representative=c))))=[12,12,24,24] := by decide

#print axioms cf3_cube_symmetry
#print axioms cf3_fe_orbit_certificate

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

private theorem sym_cube_injective (g : Fin 6) (flip : Fin 8) :
    Function.Injective (symCube g flip) := by
  intro p q hh
  have he (v : Fin 8) : cubeScore (symCube g flip v)=symScore g flip (cubeScore v) :=
    funext (sym_cube_score_table g flip v)
  have hc := congrArg cubeScore hh
  rw [he,he] at hc
  exact cubeScore_injective (sym_score_injective g flip hc)

set_option maxRecDepth 8192 in
private theorem sym_cube_surjective (g : Fin 6) (flip : Fin 8) (q : Fin 8) :
    ∃ p : Fin 8, symCube g flip p=q :=
  (by decide : ∀ g : Fin 6, ∀ flip q : Fin 8, ∃ p : Fin 8, symCube g flip p=q) g flip q

private theorem sym_multiplicity (xs : Cube) (g : Fin 6) (flip p : Fin 8) :
    multiplicities (xs.map (symCube g flip)) (symCube g flip p)=multiplicities xs p := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons,multiplicities,Pi.add_apply,ih,unitProfile]
    have he : symCube g flip p=symCube g flip q ↔ p=q :=
      ⟨fun h=>sym_cube_injective g flip h,fun h=>congrArg (symCube g flip) h⟩
    simp only [he]

private def eightBitValue (s : Nat) : Nat :=
  bit s 0+2*bit s 1+4*bit s 2+8*bit s 3+16*bit s 4+32*bit s 5+64*bit s 6+128*bit s 7

set_option maxRecDepth 8192 in
private theorem eight_bit_reconstruct : ∀ s : Fin 256, eightBitValue s.val=s.val := by decide

private theorem eight_bit_ext (s t : Nat) (hs : s<256) (ht : t<256)
    (h : ∀ p : Fin 8, bit s p.val=bit t p.val) : s=t := by
  have he : eightBitValue s=eightBitValue t := by
    unfold eightBitValue
    rw [show bit s 0=bit t 0 from h 0,show bit s 1=bit t 1 from h 1,
      show bit s 2=bit t 2 from h 2,show bit s 3=bit t 3 from h 3,
      show bit s 4=bit t 4 from h 4,show bit s 5=bit t 5 from h 5,
      show bit s 6=bit t 6 from h 6,show bit s 7=bit t 7 from h 7]
  exact (eight_bit_reconstruct ⟨s,hs⟩).symm.trans (he.trans (eight_bit_reconstruct ⟨t,ht⟩))

private theorem fe_representative_bounds : ∀ r∈feOrbitTable,
    r.representative.1<256 ∧ r.representative.2<256 ∧
    r.representative∈[(111,15),(111,102),(127,15),(127,60)] := by
  have h : feOrbitTable.all (fun r=>decide (r.representative.1<256 ∧ r.representative.2<256 ∧
      r.representative∈[(111,15),(111,102),(127,15),(127,60)]))=true := by decide
  intro r hr
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

/-- Proofs on the four representatives suffice for all 72 residual F-e mask pairs. -/
theorem cf3_fe_from_four_representatives
    (representatives : ∀ a : Cube, (cfSupportMask (multiplicities a),parityBits (multiplicities a))∈
      [(111,15),(111,102),(127,15),(127,60)] →
      ∀ v : Score, v 3=0 → 0<fibre a 0 → fibre a v≤fibre a 0)
    (xs : Cube) (hpair : (cfSupportMask (multiplicities xs),parityBits (multiplicities xs))∈residualFePairs)
    (t : Score) (ht : t 3=0) (hc : 0<fibre xs 0) : fibre xs t≤fibre xs 0 := by
  rw [←cf3_fe_orbit_certificate.1] at hpair
  obtain ⟨r,hr,hsrc⟩ := List.mem_map.mp hpair
  obtain ⟨hsbound,hwbound,hrep⟩ := fe_representative_bounds r hr
  let ys := xs.map (symCube r.permutation r.reflection)
  have hbits : ∀ p : Fin 8,
      let q := symCube r.permutation r.reflection p
      bit r.source.1 p.val=bit r.representative.1 q.val ∧
      bit r.source.2 p.val=bit r.representative.2 q.val :=
    of_decide_eq_true (List.all_eq_true.mp cf3_fe_orbit_certificate.2.1 r hr)
  have hs : cfSupportMask (multiplicities ys)=r.representative.1 := by
    apply eight_bit_ext _ _ (parityBits_lt _) hsbound
    intro q
    obtain ⟨p,rfl⟩ := sym_cube_surjective r.permutation r.reflection q
    apply Int.ofNat_inj.mp
    change (bit (cfSupportMask (multiplicities ys)) (symCube r.permutation r.reflection p).val : Int)=_
    rw [cf_support_mask_at]
    change (if 0<multiplicities ys (symCube r.permutation r.reflection p) then (1:Int) else 0)=_
    unfold ys
    rw [sym_multiplicity,←cf_support_mask_at (multiplicities xs) p]
    exact congrArg (fun n : Nat=>(n:Int)) (by simpa only [hsrc,Prod.fst] using (hbits p).1)
  have hw : parityBits (multiplicities ys)=r.representative.2 := by
    apply eight_bit_ext _ _ (parityBits_lt _) hwbound
    intro q
    obtain ⟨p,rfl⟩ := sym_cube_surjective r.permutation r.reflection q
    apply Int.ofNat_inj.mp
    rw [parityBits_at]
    unfold ys
    rw [sym_multiplicity,←parityBits_at (multiplicities xs) p]
    exact congrArg (fun n : Nat=>(n:Int)) (by simpa only [hsrc,Prod.snd] using (hbits p).2)
  have hzero : symScore r.permutation r.reflection 0=0 := by
    funext i
    simp [symScore]
  have hcentre := (cf3_cube_symmetry xs r.permutation r.reflection 0).1
  change fibre ys (symScore r.permutation r.reflection 0)=fibre xs 0 at hcentre
  rw [hzero] at hcentre
  let v := symScore r.permutation r.reflection t
  have hv : v 3=0 := (cf3_cube_symmetry xs r.permutation r.reflection t).2.trans ht
  have hx : fibre ys v=fibre xs t := (cf3_cube_symmetry xs r.permutation r.reflection t).1
  rw [←hx,←hcentre]
  exact representatives ys (by rwa [hs,hw]) v hv (by rwa [hcentre])

#print axioms cf3_fe_from_four_representatives

end
end CF028
