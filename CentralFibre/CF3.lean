import CentralFibre.CF3History
namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

/-- Prefix length of a half-open integer interval. -/
def clipPrefix (lo hi u : Int) : Int := max 0 (min hi u-lo)

/-- Length of intersection, in integer units. -/
def clippedLength (lo hi a b : Int) : Nat := (min hi b-max lo a).toNat

theorem clip_prefix_difference (lo hi a b : Int) (h : a≤b) :
    clipPrefix lo hi b-clipPrefix lo hi a=(clippedLength lo hi a b:Int) := by
  unfold clipPrefix clippedLength
  omega

private theorem clip_prefix_mono (lo hi a b : Int) (h : a≤b) :
    clipPrefix lo hi a≤clipPrefix lo hi b := by
  unfold clipPrefix
  omega

def smoothBandWeight (a : Nat) (t : Int) : Nat :=
  (if |t-1|≤(a:Int) then 1 else 0)+
  (if |t|≤(a:Int) then 2 else 0)+
  (if |t+1|≤(a:Int) then 1 else 0)

/-- The Pascal kernel allocates exactly the integer length of a clipped cell. -/
theorem smoothing_cell_length (a : Nat) (t : Int) :
    smoothBandWeight a t=clippedLength (-2*(a:Int)-1) (2*(a:Int)+1) (2*t-2) (2*t+2) := by
  unfold smoothBandWeight clippedLength
  split <;> split <;> split <;> simp only [abs_le,not_and_or,not_le] at * <;> omega

private theorem window_range_append_value (n : Nat) (f : Nat→Nat) :
    sumN (List.range (n+1)) f=sumN (List.range n) f+f n := by
  rw [List.range_succ,sumN_append]
  simp [sumN]

private theorem clip_cells_telescope (a : Nat) (lo : Int) (n : Nat) :
    (sumN (List.range n) (fun j=>smoothBandWeight a (lo+2*(j:Int))) : Int) =
      clipPrefix (-2*(a:Int)-1) (2*(a:Int)+1) (2*lo-2+4*(n:Int))-
      clipPrefix (-2*(a:Int)-1) (2*(a:Int)+1) (2*lo-2) := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    rw [window_range_append_value,Nat.cast_add,ih,smoothing_cell_length]
    rw [←clip_prefix_difference _ _ _ _ (by omega)]
    have ha : 2*(lo+2*(n:Int))-2=2*lo-2+4*(n:Int) := by omega
    have hb : 2*(lo+2*(n:Int))+2=2*lo-2+4*((n+1:Nat):Int) := by omega
    rw [ha,hb]
    omega

/-- All cells in a parity window, with the original endpoints included.
An empty parity window has zero clipped length. -/
theorem parity_window_clip (a : Nat) (lo hi : Int) (hp : lo%2=hi%2) :
    sumN (List.range (((hi-lo)/2+1).toNat))
      (fun j=>smoothBandWeight a (lo+2*(j:Int))) =
    clippedLength (-2*(a:Int)-1) (2*(a:Int)+1) (2*lo-2) (2*hi+2) := by
  by_cases h : lo≤hi
  · apply Int.ofNat_inj.mp
    rw [clip_cells_telescope,←clip_prefix_difference _ _ _ _ (by omega)]
    have he : 2*lo-2+4*((((hi-lo)/2+1).toNat:Nat):Int)=2*hi+2 := by omega
    rw [he]
  · have hh : ((hi-lo)/2+1).toNat=0 := by omega
    rw [hh]
    change 0=clippedLength _ _ _ _
    unfold clippedLength
    omega

/-- The window in the first compensator at a fixed value of the second. -/
def twoBandRow (a : Nat) (A B c d s : Int) : Nat :=
  let lo := max (c-s-A) (d+s-B)
  let hi := min (c-s+A) (d+s+B)
  sumN (List.range (((hi-lo)/2+1).toNat)) (fun j=>smoothBandWeight a (lo+2*(j:Int)))

/-- The corresponding length after translating the second variable by the
difference of the two band centres divided by two. -/
def twoBandLength (a : Nat) (A B α y : Int) : Nat :=
  clippedLength (-2*(a:Int)-1) (2*(a:Int)+1)
    (max (2*(α-y)-2*A-2) (2*(α+y)-2*B-2))
    (min (2*(α-y)+2*A+2) (2*(α+y)+2*B+2))

theorem two_band_row_length (a : Nat) (A B α β s : Int) (hA : A%2=1) (hB : B%2=1) :
    twoBandRow a A B (α+β) (α-β) s=twoBandLength a A B α (s-β) := by
  unfold twoBandRow twoBandLength
  rw [parity_window_clip]
  · congr 1 <;> omega
  · omega

/-- Conditions for an intersection length of at least z integer units. -/
theorem two_band_length_level (a : Nat) (A B α y : Int) (z : Nat) (hz : 0<z) :
    z≤twoBandLength a A B α y ↔
      (z:Int)≤4*(a:Int)+2 ∧ (z:Int)≤4*A+4 ∧ (z:Int)≤4*B+4 ∧
      |2*(y-α)|≤2*(a:Int)+2*A+3-z ∧
      |2*(y+α)|≤2*(a:Int)+2*B+3-z ∧
      |4*y|≤2*A+2*B+4-z := by
  unfold twoBandLength clippedLength
  constructor
  · intro h
    refine ⟨?_,?_,?_,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;> omega
  · rintro ⟨h0,h1,h2,ha,hb,hc⟩
    obtain ⟨ha0,ha1⟩ := abs_le.mp ha
    obtain ⟨hb0,hb1⟩ := abs_le.mp hb
    obtain ⟨hc0,hc1⟩ := abs_le.mp hc
    omega

#print axioms clip_prefix_difference
#print axioms smoothing_cell_length
#print axioms parity_window_clip
#print axioms two_band_row_length
#print axioms two_band_length_level

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

private theorem layer_perm_sum {α : Type} {xs ys : List α} (hp : xs.Perm ys) (f : α→Nat) :
    sumN xs f=sumN ys f := by
  induction hp with
  | nil => rfl
  | cons a _ ih => exact congrArg (fun n=>f a+n) ih
  | swap a b xs => simp only [sumN,List.map_cons,List.sum_cons]; ac_rfl
  | trans p q hp hq => exact hp.trans hq

private theorem layer_sum_subset {α : Type} [DecidableEq α] (xs ys : List α)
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
      have hp := layer_perm_sum (List.perm_cons_erase hm) g
      change sumN ys g=g a+sumN (ys.erase a) g at hp
      change f a+sumN xs f≤_
      rw [hp]
      apply Nat.add_le_add hg
      apply ih _ hnx
      intro b hb hnb
      obtain ⟨hy,hval⟩ := h b (List.mem_cons_of_mem _ hb) hnb
      exact ⟨(List.mem_erase_of_ne (by intro he; exact hna (he ▸ hb))).mpr hy,hval⟩

private theorem layer_nodup_map {α β : Type} (f : α→β) (hf : Function.Injective f)
    (xs : List α) (hn : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha,hx⟩ := List.nodup_cons.mp hn
    apply List.nodup_cons.mpr
    refine ⟨?_,ih hx⟩
    intro hm
    obtain ⟨b,hb,he⟩ := List.mem_map.mp hm
    exact ha (hf he ▸ hb)

private theorem layer_window_nodup (a : Int) (n : Nat) : (integerWindow a n).Nodup := by
  apply layer_nodup_map _ _ _ List.nodup_range
  intro i j h
  change a+(i:Int)=a+(j:Int) at h
  omega

private theorem layer_sum_add {α : Type} (xs : List α) (f g : α→Nat) :
    sumN xs (fun x=>f x+g x)=sumN xs f+sumN xs g := by
  induction xs with
  | nil => simp [sumN]
  | cons x xs ih =>
    change f x+g x+sumN xs (fun y=>f y+g y)=f x+sumN xs f+(g x+sumN xs g)
    rw [ih]
    ac_rfl

private theorem layer_sum_const {α : Type} (xs : List α) (k : Nat) :
    sumN xs (fun _=>k)=xs.length*k := by
  induction xs with
  | nil => simp [sumN]
  | cons x xs ih =>
    change k+sumN xs (fun _=>k)=(xs.length+1)*k
    rw [ih,Nat.add_mul,Nat.one_mul,Nat.add_comm]

private theorem layer_sum_swap {α β : Type} (xs : List α) (ys : List β) (f : α→β→Nat) :
    sumN xs (fun x=>sumN ys (f x))=sumN ys (fun y=>sumN xs (fun x=>f x y)) := by
  induction xs with
  | nil => change 0=sumN ys (fun _=>0); rw [layer_sum_const,Nat.mul_zero]
  | cons x xs ih =>
    change sumN ys (f x)+sumN xs (fun x=>sumN ys (f x))=
      sumN ys (fun y=>f x y+sumN xs (fun x=>f x y))
    rw [ih,layer_sum_add]

private theorem level_sum_range (M n : Nat) (h : n≤M) :
    sumN (List.range M) (fun j=>if j<n then 1 else 0)=n := by
  induction M generalizing n with
  | zero =>
    have hh : n=0 := by omega
    subst n
    rfl
  | succ M ih =>
    rw [List.range_succ,sumN_append]
    by_cases hn : n≤M
    · rw [ih n hn]
      simp [sumN,show ¬ M<n by omega]
    · have he : n=M+1 := by omega
      subst n
      have hh := ih M (Nat.le_refl M)
      have hc : (fun j : Nat=>if j<M+1 then 1 else 0) = fun j =>
          (if j<M then 1 else 0)+(if j=M then 1 else 0) := by
        funext j
        by_cases hlt : j<M
        · simp [hlt,show j<M+1 by omega,show j≠M by omega]
        · by_cases he : j=M
          · subst j; simp
          · simp [hlt,he,show ¬j<M+1 by omega]
      rw [hc,layer_sum_add,hh]
      have hzero : sumN (List.range M) (fun j=>if j=M then 1 else 0)=0 := by
        apply Nat.le_antisymm _ (Nat.zero_le _)
        change sumN _ _≤sumN ([] : List Nat) (fun _=>0)
        apply layer_sum_subset _ _ _ _ List.nodup_range
        intro j hj hn
        have hj' := List.mem_range.mp hj
        have hn' : ¬ j=M := by omega
        exact False.elim (hn (if_neg hn'))
      rw [hzero]
      simp [sumN]

private theorem window_length (a : Int) (n : Nat) : (integerWindow a n).length=n := by
  simp [integerWindow]

private theorem translated_window_sum (f : Int→Nat) (lo v : Int) (n : Nat) :
    sumN (integerWindow lo n) (fun t=>f (t-v))=
      sumN (integerWindow (lo-v) n) f := by
  simp only [integerWindow,sumN_map]
  apply congrArg (sumN _)
  funext j
  congr 1
  omega

private def layerWindow (b : Nat) (β : Int) : List Int := integerWindow (-(b:Int)-β) (2*b+1)

private theorem layer_window_mem (b : Nat) (β y : Int) :
    y∈layerWindow b β ↔ |y+β|≤(b:Int) := by
  unfold layerWindow
  rw [mem_integer_window,abs_le]
  omega

private theorem two_band_level_dominance (a b : Nat) (A B α β : Int) (z : Nat) (hz : 0<z) :
    sumN (layerWindow b β) (fun y=>if z≤twoBandLength a A B α y then 1 else 0)≤
    sumN (layerWindow b 0) (fun y=>if z≤twoBandLength a A B 0 y then 1 else 0) := by
  let f := fun y : Int=>if z≤twoBandLength a A B α y then 1 else 0
  let g := fun y : Int=>if z≤twoBandLength a A B 0 y then 1 else 0
  let u := (2*(a:Int)+2*A+3-z)/2
  let v := (2*(a:Int)+2*B+3-z)/2
  let w := (2*A+2*B+4-z)/4
  let k := min (min u v) (min w (b:Int))
  change sumN (layerWindow b β) f≤sumN (layerWindow b 0) g
  by_cases hex : ∃ y : Int, y∈layerWindow b β ∧ z≤twoBandLength a A B α y
  · obtain ⟨y,_,hy⟩ := hex
    obtain ⟨h0,h1,h2,ha,hb,hc⟩ := (two_band_length_level a A B α y z hz).mp hy
    have hu : 0≤u := by have := abs_nonneg (2*(y-α)); dsimp [u]; omega
    have hv : 0≤v := by have := abs_nonneg (2*(y+α)); dsimp [v]; omega
    have hw : 0≤w := by have := abs_nonneg (4*y); dsimp [w]; omega
    have hk : 0≤k := by dsimp [k]; omega
    let N := (2*k+1).toNat
    obtain ⟨shift,hshift⟩ :
        ∃ shift : Int, ∀ t∈layerWindow b β, z≤twoBandLength a A B α t → |t-shift|≤k := by
      have hA (t : Int) (h : z≤twoBandLength a A B α t) : |t-α|≤u := by
        have hh := ((two_band_length_level a A B α t z hz).mp h).2.2.2.1
        obtain ⟨hl,hu⟩ := abs_le.mp hh
        apply abs_le.mpr
        dsimp [u]
        omega
      have hB (t : Int) (h : z≤twoBandLength a A B α t) : |t+α|≤v := by
        have hh := ((two_band_length_level a A B α t z hz).mp h).2.2.2.2.1
        obtain ⟨hl,hu⟩ := abs_le.mp hh
        apply abs_le.mpr
        dsimp [v]
        omega
      have hC (t : Int) (h : z≤twoBandLength a A B α t) : |t|≤w := by
        have hh := ((two_band_length_level a A B α t z hz).mp h).2.2.2.2.2
        obtain ⟨hl,hu⟩ := abs_le.mp hh
        apply abs_le.mpr
        dsimp [w]
        omega
      rcases min_choice (min u v) (min w (b:Int)) with hk1|hk1
      · rcases min_choice u v with hkv|hkv
        · exact ⟨α,fun t _ h=>by dsimp [k]; rw [hk1,hkv]; exact hA t h⟩
        · exact ⟨-α,fun t _ h=>by dsimp [k]; rw [hk1,hkv,sub_neg_eq_add]; exact hB t h⟩
      · rcases min_choice w (b:Int) with hkv|hkv
        · exact ⟨0,fun t _ h=>by dsimp [k]; rw [hk1,hkv,sub_zero]; exact hC t h⟩
        · exact ⟨-β,fun t ht _=>by dsimp [k]; rw [hk1,hkv,sub_neg_eq_add]; exact (layer_window_mem b β t).mp ht⟩
    have hUpper : sumN (layerWindow b β) f≤N := by
      rw [←show sumN (integerWindow (shift-k) N) (fun _=>1)=N by rw [layer_sum_const,window_length,Nat.mul_one]]
      apply layer_sum_subset _ _ _ _ (layer_window_nodup _ _)
      intro t ht hn
      have hgood : z≤twoBandLength a A B α t := by by_contra hb; exact hn (if_neg hb)
      have hh := hshift t ht hgood
      rw [mem_integer_window]
      obtain ⟨hl,hu⟩ := abs_le.mp hh
      refine ⟨⟨by omega,?_⟩,by simp [f,hgood]⟩
      dsimp [N]
      omega
    have hLower : N≤sumN (layerWindow b 0) g := by
      rw [←show sumN (integerWindow (-k) N) (fun _=>1)=N by rw [layer_sum_const,window_length,Nat.mul_one]]
      apply layer_sum_subset _ _ _ _ (layer_window_nodup _ _)
      intro t ht _
      obtain ⟨hl,hhi⟩ := (mem_integer_window _ _ _).mp ht
      have hr : -k≤t ∧ t≤k := by dsimp [N] at hhi; omega
      have hku : k≤u := by dsimp [k]; omega
      have hkv : k≤v := by dsimp [k]; omega
      have hkw : k≤w := by dsimp [k]; omega
      have hkb : k≤(b:Int) := by dsimp [k]; omega
      have hgood : z≤twoBandLength a A B 0 t := by
        apply (two_band_length_level a A B 0 t z hz).mpr
        refine ⟨h0,h1,h2,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;>
          dsimp [u,v,w] at hku hkv hkw <;> omega
      exact ⟨(layer_window_mem b 0 t).mpr (abs_le.mpr ⟨by omega,by omega⟩),by simp [g,hgood]⟩
    exact hUpper.trans hLower
  · have hh : sumN (layerWindow b β) f=0 := by
      apply Nat.le_antisymm _ (Nat.zero_le _)
      change sumN _ _≤sumN ([] : List Int) (fun _=>0)
      apply layer_sum_subset _ _ _ _ (layer_window_nodup _ _)
      intro y hy hn
      have hgood : ¬ z≤twoBandLength a A B α y := fun h=>hex ⟨y,hy,h⟩
      exact False.elim (hn (if_neg hgood))
    rw [hh]
    exact Nat.zero_le _

private theorem two_band_length_bound (a : Nat) (A B α y : Int) :
    twoBandLength a A B α y≤4*a+2 := by
  unfold twoBandLength clippedLength
  omega

/-- Uniform two-compensator layers with a Pascal kernel in the first factor.
Both phase classes are included through the integer translations α and β. -/
theorem two_compensator_layer_centre (a b : Nat) (A B α β : Int)
    (hA : A%2=1) (hB : B%2=1) :
    sumN (integerWindow (-(b:Int)) (2*b+1)) (twoBandRow a A B (α+β) (α-β))≤
      sumN (integerWindow (-(b:Int)) (2*b+1)) (twoBandRow a A B 0 0) := by
  have horig : twoBandRow a A B (α+β) (α-β)=fun s=>twoBandLength a A B α (s-β) :=
    funext (fun s=>two_band_row_length a A B α β s hA hB)
  have hcentre : twoBandRow a A B 0 0=twoBandLength a A B 0 := by
    funext y
    simpa using two_band_row_length a A B 0 0 y hA hB
  rw [horig,hcentre,translated_window_sum]
  let M := 4*a+2
  have he (α : Int) (ys : List Int) :
      sumN ys (twoBandLength a A B α)=
        sumN (List.range M) (fun j=>sumN ys (fun y=>
          if j+1≤twoBandLength a A B α y then 1 else 0)) := by
    have hf (y : Int) :
        twoBandLength a A B α y=sumN (List.range M) (fun j=>
          if j+1≤twoBandLength a A B α y then 1 else 0) := by
      have hl := level_sum_range M _ (two_band_length_bound a A B α y)
      have hi (j : Nat) : j+1≤twoBandLength a A B α y ↔ j<twoBandLength a A B α y := by omega
      simpa only [hi] using hl.symm
    calc
      _ = sumN ys (fun y=>sumN (List.range M) (fun j=>
            if j+1≤twoBandLength a A B α y then 1 else 0)) :=
          congrArg (sumN ys) (funext hf)
      _ = _ := layer_sum_swap _ _ _
  rw [show integerWindow (-(b:Int)) (2*b+1)=layerWindow b 0 by simp [layerWindow]]
  change sumN (layerWindow b β) (twoBandLength a A B α)≤
    sumN (layerWindow b 0) (twoBandLength a A B 0)
  rw [he,he]
  apply sumN_mono
  intro j _
  exact two_band_level_dominance a b A B α β (j+1) (by omega)

#print axioms two_compensator_layer_centre

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

private theorem even_pascal_to_signed (m : Nat) (t : Int) :
    oneDimensional (2*m) (2*t)=evenRowWeight m t := by
  by_cases ht : -(m:Int)≤t
  · let k:=((m:Int)+t).toNat
    have hk : (k:Int)=(m:Int)+t := Int.toNat_of_nonneg (by omega)
    have harg : 2*(k:Int)-((2*m:Nat):Int)=2*t := by omega
    rw [←harg,oneDimensional_binomial]
    by_cases h : |t|≤(m:Int)
    · rw [evenRowWeight,if_pos h]
    · have hlt : 2*m<k := by
        have hh : ¬ (-(m:Int)≤t ∧ t≤(m:Int)) := fun hp=>h (abs_le.mpr hp)
        omega
      rw [choosePascal_outside _ _ hlt,evenRowWeight,if_neg h]
  · have hh : ¬ |t|≤(m:Int) := fun h=>ht (abs_le.mp h).1
    rw [evenRowWeight,if_neg hh,oneDimensional_below]
    omega

theorem even_row_pascal_kernel (m : Nat) (t : Int) :
    evenRowWeight (m+1) t=
      evenRowWeight m (t-1)+2*evenRowWeight m t+evenRowWeight m (t+1) := by
  rw [←even_pascal_to_signed (m+1),show 2*(m+1)=2*m+1+1 by omega]
  simp only [oneDimensional]
  rw [show 2*t-1-1=2*(t-1) by omega,show 2*t-1+1=2*t by omega,
    show 2*t+1-1=2*t by omega,show 2*t+1+1=2*(t+1) by omega]
  change (oneDimensional (2*m) (2*(t-1))+oneDimensional (2*m) (2*t))+
    (oneDimensional (2*m) (2*t)+oneDimensional (2*m) (2*(t+1)))=_
  rw [even_pascal_to_signed m (t-1),even_pascal_to_signed m t,even_pascal_to_signed m (t+1)]
  omega

def evenBandDrop (m r : Nat) : Nat := evenRowWeight m r-evenRowWeight m (r+1 : Nat)

private theorem even_layer_step (m r : Nat) :
    evenRowWeight m (r+1 : Nat)≤evenRowWeight m r := by
  apply even_row_radial_mono
  rw [abs_of_nonneg (by omega : (0:Int)≤r),abs_of_nonneg (by omega : (0:Int)≤(r+1:Nat))] <;> omega

private theorem even_layer_monotone (m j n : Nat) (h : j≤n) :
    evenRowWeight m n≤evenRowWeight m j := by
  induction n generalizing j with
  | zero =>
    have : j=0 := by omega
    subst j
    rfl
  | succ n ih =>
    by_cases hj : j=n+1
    · subst j; rfl
    · exact le_trans (even_layer_step m n) (ih j (by omega))

private theorem even_layer_telescope (m j n : Nat) :
    sumN (List.range n) (fun r=>if j≤r then evenBandDrop m r else 0)=
    evenRowWeight m j-evenRowWeight m (max j n:Nat) := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    rw [List.range_succ,sumN_append]
    change _+(if j≤n then evenBandDrop m n else 0)=_
    rw [ih]
    by_cases h : j≤n
    · rw [if_pos h,max_eq_right h,max_eq_right (by omega),evenBandDrop]
      have hstep := even_layer_step m n
      have hmon := even_layer_monotone m j n h
      omega
    · rw [if_neg h,max_eq_left (by omega),max_eq_left (by omega)]
      simp

theorem even_row_band_layers (m : Nat) (t : Int) :
    evenRowWeight m t=
      sumN (List.range (m+1)) (fun r=>if |t|≤(r:Int) then evenBandDrop m r else 0) := by
  let k := t.natAbs
  have he : |t|=(k:Int) := (Int.natCast_natAbs t).symm
  have hv : evenRowWeight m t=evenRowWeight m k := by
    apply le_antisymm <;> apply even_row_radial_mono
    · rw [he,abs_of_nonneg (by omega : (0:Int)≤k)]
    · rw [he,abs_of_nonneg (by omega : (0:Int)≤k)]
  have he' (r : Nat) : |t|≤(r:Int) ↔ k≤r := by rw [he]; omega
  have hz : evenRowWeight m (max k (m+1):Nat)=0 := by
    unfold evenRowWeight
    have h : ¬|((max k (m+1):Nat):Int)|≤(m:Int) := by
      rw [abs_of_nonneg (by omega : (0:Int)≤(max k (m+1):Nat))]
      omega
    rw [if_neg h]
  simp_rw [he']
  rw [hv,even_layer_telescope,hz,Nat.sub_zero]

private theorem layer_sum_mul_left {α : Type} (ls : List α) (a : Nat) (f : α→Nat) :
    sumN ls (fun x=>a*f x)=a*sumN ls f := by
  induction ls with
  | nil => simp [sumN]
  | cons x xs ih =>
    change a*f x+sumN xs (fun x=>a*f x)=a*(f x+sumN xs f)
    rw [ih,Nat.mul_add]

private theorem layer_sum_mul_right {α : Type} (ls : List α) (a : Nat) (f : α→Nat) :
    sumN ls (fun x=>f x*a)=sumN ls f*a := by
  simpa only [Nat.mul_comm] using layer_sum_mul_left ls a f

theorem even_row_pascal_layers (m : Nat) (t : Int) :
    evenRowWeight (m+1) t=
      sumN (List.range (m+1)) (fun r=>evenBandDrop m r*smoothBandWeight r t) := by
  rw [even_row_pascal_kernel,even_row_band_layers m (t-1),even_row_band_layers m t,
    even_row_band_layers m (t+1),←layer_sum_mul_left,←layer_sum_add,←layer_sum_add]
  apply congrArg (sumN _)
  funext r
  by_cases h0 : |t-1|≤(r:Int) <;> by_cases h1 : |t|≤(r:Int) <;>
    by_cases h2 : |t+1|≤(r:Int) <;> simp [smoothBandWeight,h0,h1,h2] <;> omega

private theorem interval_abs_mem (b : Nat) (s : Int) :
    s∈integerWindow (-(b:Int)) (2*b+1) ↔ |s|≤(b:Int) := by
  rw [mem_integer_window,abs_le]
  omega

private theorem layer_window_cut (n b : Nat) (h : b≤n) (f : Int→Nat) :
    sumN (integerWindow (-(n:Int)) (2*n+1)) (fun s=>if |s|≤(b:Int) then f s else 0)=
      sumN (integerWindow (-(b:Int)) (2*b+1)) f := by
  apply Nat.le_antisymm
  · apply layer_sum_subset _ _ _ _ (layer_window_nodup _ _)
    intro s _ hn
    have hs : |s|≤(b:Int) := by by_contra hb; exact hn (if_neg hb)
    exact ⟨(interval_abs_mem b s).mpr hs,Nat.le_of_eq (if_pos hs)⟩
  · apply layer_sum_subset _ _ _ _ (layer_window_nodup _ _)
    intro s hs _
    have hb := (interval_abs_mem b s).mp hs
    exact ⟨(interval_abs_mem n s).mpr (by omega),Nat.le_of_eq (if_pos hb).symm⟩

private def binomialBandRow (m : Nat) (A B c d s : Int) : Nat :=
  let lo := max (c-s-A) (d+s-B)
  let hi := min (c-s+A) (d+s+B)
  sumN (List.range (((hi-lo)/2+1).toNat)) (fun j=>evenRowWeight m (lo+2*(j:Int)))

/-- Weighted intersection of the two odd-radius bands, with the appropriate
stride-two sampling built into each row. -/
def twoBandWeighted (m n : Nat) (A B c d : Int) : Nat :=
  sumN (integerWindow (-(n:Int)) (2*n+1))
    (fun s=>evenRowWeight n s*binomialBandRow m A B c d s)

private theorem two_band_weighted_expand (m n : Nat) (A B c d : Int) :
    twoBandWeighted (m+1) n A B c d=
      sumN (List.range (m+1)) (fun a=>sumN (List.range (n+1)) (fun b=>
        evenBandDrop m a*evenBandDrop n b*
          sumN (integerWindow (-(b:Int)) (2*b+1)) (twoBandRow a A B c d))) := by
  have hrow (s : Int) : binomialBandRow (m+1) A B c d s=
      sumN (List.range (m+1)) (fun a=>evenBandDrop m a*twoBandRow a A B c d s) := by
    unfold binomialBandRow twoBandRow
    simp_rw [even_row_pascal_layers,layer_sum_swap _ (List.range (m+1)),layer_sum_mul_left]
  unfold twoBandWeighted
  simp_rw [hrow,even_row_band_layers n]
  let xs := integerWindow (-(n:Int)) (2*n+1)
  let as := List.range (m+1)
  let bs := List.range (n+1)
  let H := fun (s : Int) (b : Nat)=>if |s|≤(b:Int) then evenBandDrop n b else 0
  let C := fun (a : Nat) (s : Int)=>evenBandDrop m a*twoBandRow a A B c d s
  change sumN xs (fun s=>sumN bs (H s)*sumN as (fun a=>C a s))=_
  have h (s : Int) : sumN bs (H s)*sumN as (fun a=>C a s)=
      sumN as (fun a=>sumN bs (fun b=>H s b*C a s)) := by
    simp only [layer_sum_mul_right,layer_sum_mul_left]
  simp_rw [h,layer_sum_swap xs as,layer_sum_swap xs bs]
  apply congrArg (sumN as); funext a
  apply Nat.le_antisymm <;> apply sumN_mono <;> intro b hb
  all_goals
    have hbn : b≤n := by have := List.mem_range.mp hb; omega
    have he (s : Int) : H s b*C a s=
        (evenBandDrop m a*evenBandDrop n b)*(if |s|≤(b:Int) then twoBandRow a A B c d s else 0) := by
      by_cases hh : |s|≤(b:Int)
      · simp only [H,C,if_pos hh]; ac_rfl
      · simp [H,hh]
    simp_rw [he,layer_sum_mul_left]
    rw [layer_window_cut n b hbn]

/-- Arbitrary binomial multiplicities on the two compensating profiles. -/
theorem two_band_weighted_centre (m n : Nat) (hm : 0<m) (A B c d : Int)
    (hA : A%2=1) (hB : B%2=1) (hcd : c%2=d%2) :
    twoBandWeighted m n A B c d≤twoBandWeighted m n A B 0 0 := by
  cases m with
  | zero => omega
  | succ m =>
    let α := (c+d)/2
    let β := (c-d)/2
    have hc : α+β=c := by dsimp [α,β]; omega
    have hd : α-β=d := by dsimp [α,β]; omega
    rw [two_band_weighted_expand,two_band_weighted_expand]
    apply sumN_mono
    intro a _
    apply sumN_mono
    intro b _
    exact Nat.mul_le_mul_left _
      (by simpa only [hc,hd] using two_compensator_layer_centre a b A B α β hA hB)

#print axioms even_row_pascal_kernel
#print axioms even_row_band_layers
#print axioms two_band_weighted_centre

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

private def binomialStride (lo hi : Int) : List Int :=
  (List.range (((hi-lo)/2+1).toNat)).map fun j : Nat=>lo+2*(j:Int)

private theorem binomial_stride_mem (lo hi t : Int) :
    t∈binomialStride lo hi ↔ lo≤t ∧ t≤hi ∧ t%2=lo%2 := by
  constructor
  · intro hm
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
    have hh := List.mem_range.mp hj
    omega
  · rintro ⟨hl,hh,hp⟩
    refine List.mem_map.mpr ⟨((t-lo)/2).toNat,List.mem_range.mpr (by omega),by omega⟩

private theorem binomial_stride_nodup (lo hi : Int) : (binomialStride lo hi).Nodup := by
  unfold binomialStride
  apply layer_nodup_map _ _ _ List.nodup_range
  intro i j hh
  change lo+2*(i:Int)=lo+2*(j:Int) at hh
  omega

private def rectangleOK (A B c d p t s : Int) : Prop :=
  (t+s)%2=p ∧ |t+s-c|≤A ∧ |t-s-d|≤B

local instance (A B c d p t s : Int) : Decidable (rectangleOK A B c d p t s) := by
  unfold rectangleOK
  infer_instance

/-- Exact conversion of a rectangle row to its stride-two parity interval. -/
theorem binomial_band_row_filter (m : Nat) (A B c d p s : Int)
    (hA : A%2=1) (hB : B%2=1) (hcd : c%2=d%2)
    (hp : p=0 ∨ p=1) (hpc : (p-c)%2=1) :
    binomialBandRow m A B c d s =
      sumN (integerWindow (-(m:Int)) (2*m+1))
        (fun t=>if rectangleOK A B c d p t s then evenRowWeight m t else 0) := by
  let lo := max (c-s-A) (d+s-B)
  let hi := min (c-s+A) (d+s+B)
  let xs := binomialStride lo hi
  let ys := integerWindow (-(m:Int)) (2*m+1)
  have he (t : Int) : t∈xs ↔ rectangleOK A B c d p t s := by
    change t∈binomialStride lo hi ↔ _
    rw [binomial_stride_mem]
    unfold rectangleOK
    dsimp [lo,hi]
    constructor
    · rintro ⟨h0,h1,h2⟩
      rcases hp with hh|hh <;> refine ⟨by omega,abs_le.mpr ⟨by omega,by omega⟩,abs_le.mpr ⟨by omega,by omega⟩⟩
    · rintro ⟨h0,h1,h2⟩
      obtain ⟨hl,hu⟩ := abs_le.mp h1
      obtain ⟨hl',hu'⟩ := abs_le.mp h2
      rcases hp with hh|hh <;> omega
  have hn : binomialBandRow m A B c d s=sumN xs (evenRowWeight m) := by
    unfold binomialBandRow xs binomialStride
    rw [sumN_map]
  rw [hn]
  apply Nat.le_antisymm
  · apply layer_sum_subset _ _ _ _ (binomial_stride_nodup lo hi)
    intro t ht hn'
    have hrect := (he t).mp ht
    have hb : |t|≤(m:Int) := by by_contra hb; exact hn' (if_neg hb)
    exact ⟨(interval_abs_mem m t).mpr hb,Nat.le_of_eq (if_pos hrect).symm⟩
  · apply layer_sum_subset _ _ _ _ (layer_window_nodup _ _)
    intro t ht hn'
    have hh : rectangleOK A B c d p t s := by by_contra hb; exact hn' (if_neg hb)
    exact ⟨(he t).mpr hh,Nat.le_of_eq (if_pos hh)⟩

private def tetraCompSign (j i : Fin 4) : Int := if j=i then -1 else 1

private def twoUniform (m n : Nat) (j k : Fin 4) (p : Int)
    (δ : Fin 4→Int) (r : Fin 4→Nat) : Nat :=
  sumN (integerWindow (-(n:Int)) (2*n+1)) (fun s=>evenRowWeight n s*
    sumN (integerWindow (-(m:Int)) (2*m+1)) (fun t=>
      if (t+s)%2=p ∧ ∀ i, |tetraCompSign j i*t+tetraCompSign k i*s-δ i|≤2*(r i:Int)+1
      then evenRowWeight m t else 0))

private theorem two_other_indices (j k : Fin 4) (h : j≠k) :
    ∃ u v : Fin 4, u≠j ∧ u≠k ∧ v≠j ∧ v≠k ∧ (∀ i : Fin 4, i=j ∨ i=k ∨ i=u ∨ i=v) :=
  (by decide : ∀ j k : Fin 4, j≠k →
    ∃ u v : Fin 4, u≠j ∧ u≠k ∧ v≠j ∧ v≠k ∧ (∀ i : Fin 4, i=j ∨ i=k ∨ i=u ∨ i=v)) j k h

private theorem two_uniform_rect_centre (m n : Nat) (j k u v : Fin 4)
    (hjk : j≠k) (hu : u≠j ∧ u≠k) (hv : v≠j ∧ v≠k)
    (hcover : ∀ i : Fin 4, i=j ∨ i=k ∨ i=u ∨ i=v)
    (r : Fin 4→Nat) :
    twoUniform m n j k 1 0 r =
      twoBandWeighted m n (2*(min (r u) (r v):Nat)+1) (2*(min (r j) (r k):Nat)+1) 0 0 := by
  let A : Int := 2*(min (r u) (r v):Nat)+1
  let B : Int := 2*(min (r j) (r k):Nat)+1
  have hA : A%2=1 := by dsimp [A]; omega
  have hB : B%2=1 := by dsimp [B]; omega
  have hAA : A=min (2*(r u:Int)+1) (2*(r v:Int)+1) := by dsimp [A]; omega
  have hBB : B=min (2*(r j:Int)+1) (2*(r k:Int)+1) := by dsimp [B]; omega
  have hcond (t s : Int) :
      ((t+s)%2=1 ∧ ∀ i, |tetraCompSign j i*t+tetraCompSign k i*s-(0:Fin 4→Int) i|≤2*(r i:Int)+1)
        ↔ rectangleOK A B 0 0 1 t s := by
    constructor
    · rintro ⟨hp,h⟩
      have ha := h u
      have hb := h v
      have hc := h j
      have hd := h k
      simp only [tetraCompSign,if_neg (Ne.symm hu.1),if_neg (Ne.symm hu.2),
        if_neg (Ne.symm hv.1),if_neg (Ne.symm hv.2),if_pos rfl,if_true,
        if_neg hjk,if_neg (Ne.symm hjk),Pi.zero_apply,sub_zero,one_mul,neg_one_mul] at ha hb hc hd
      rw [show -t+s= -(t-s) by omega,abs_neg] at hc
      rw [show t+ -s=t-s by omega] at hd
      exact ⟨hp,by rw [sub_zero,hAA]; omega,by rw [sub_zero,hBB]; omega⟩
    · rintro ⟨hp,ha,hb⟩
      rw [sub_zero,hAA] at ha
      rw [sub_zero,hBB] at hb
      refine ⟨hp,?_⟩
      intro i
      rcases hcover i with rfl|rfl|rfl|rfl
      · simp only [tetraCompSign,if_pos rfl,if_true,if_neg (Ne.symm hjk),Pi.zero_apply,sub_zero,one_mul,neg_one_mul]
        rw [show -t+s= -(t-s) by omega,abs_neg]
        omega
      · simp only [tetraCompSign,if_pos rfl,if_true,if_neg hjk,Pi.zero_apply,sub_zero,one_mul,neg_one_mul]
        rw [show t+ -s=t-s by omega]
        omega
      · simp only [tetraCompSign,if_neg (Ne.symm hu.1),if_neg (Ne.symm hu.2),
          Pi.zero_apply,sub_zero,one_mul]
        omega
      · simp only [tetraCompSign,if_neg (Ne.symm hv.1),if_neg (Ne.symm hv.2),
          Pi.zero_apply,sub_zero,one_mul]
        omega
  change twoUniform m n j k 1 0 r=twoBandWeighted m n A B 0 0
  unfold twoUniform twoBandWeighted
  apply congrArg (sumN _)
  funext s
  rw [binomial_band_row_filter m A B 0 0 1 s hA hB (by decide) (Or.inr rfl) (by decide)]
  congr 1
  apply congrArg (sumN _)
  funext t
  by_cases hh : rectangleOK A B 0 0 1 t s
  · rw [if_pos hh,if_pos ((hcond t s).mpr hh)]
  · rw [if_neg hh,if_neg (fun h=>hh ((hcond t s).mp h))]

private theorem two_uniform_rect_upper (m n : Nat) (j k u v : Fin 4)
    (hjk : j≠k) (hu : u≠j ∧ u≠k) (hv : v≠j ∧ v≠k)
    (δ : Fin 4→Int) (ho : ∀ i, δ i%2=1) (r : Fin 4→Nat) :
    ∃ c d : Int, c%2=d%2 ∧
    twoUniform m n j k 0 δ r≤
      twoBandWeighted m n (2*(min (r u) (r v):Nat)+1) (2*(min (r j) (r k):Nat)+1) c d := by
  let A : Int := 2*(min (r u) (r v):Nat)+1
  let B : Int := 2*(min (r j) (r k):Nat)+1
  let c := if r u≤r v then δ u else δ v
  let d := if r j≤r k then -δ j else δ k
  have hA : A%2=1 := by dsimp [A]; omega
  have hB : B%2=1 := by dsimp [B]; omega
  have hc : c%2=1 := by
    dsimp [c]
    split <;> apply ho
  have hd : d%2=1 := by
    dsimp [d]
    split
    · have h := ho j; omega
    · exact ho k
  refine ⟨c,d,hc.trans hd.symm,?_⟩
  unfold twoUniform twoBandWeighted
  apply sumN_mono
  intro s _
  apply Nat.mul_le_mul_left
  rw [binomial_band_row_filter m A B c d 0 s hA hB (hc.trans hd.symm) (Or.inl rfl) (by omega)]
  apply sumN_mono
  intro t _
  split
  next h =>
    obtain ⟨hp,h⟩ := h
    have ha := h u
    have hb := h v
    have h1 := h j
    have h2 := h k
    simp only [tetraCompSign,if_neg (Ne.symm hu.1),if_neg (Ne.symm hu.2),
      if_neg (Ne.symm hv.1),if_neg (Ne.symm hv.2),if_pos rfl,if_true,
      if_neg hjk,if_neg (Ne.symm hjk),one_mul,neg_one_mul] at ha hb h1 h2
    have hrect : rectangleOK A B c d 0 t s := by
      refine ⟨hp,?_,?_⟩
      · dsimp [A,c]
        by_cases hh : r u≤r v
        · simpa only [if_pos hh,min_eq_left hh] using ha
        · simpa only [if_neg hh,min_eq_right (by omega : r v≤r u)] using hb
      · dsimp [B,d]
        by_cases hh : r j≤r k
        · rw [if_pos hh,min_eq_left hh,show t-s- -δ j= -(-t+s-δ j) by omega,abs_neg]; exact h1
        · rw [if_neg hh,min_eq_right (by omega : r k≤r j),show t-s-δ k=t+ -s-δ k by omega]; exact h2
    rw [if_pos hrect]
  next => exact Nat.zero_le _

/-- Every uniform layer for the odd tetrahedron with two compensators is centrally dominated. -/
theorem two_compensator_uniform_centre (m n : Nat) (hm : 0<m) (j k : Fin 4)
    (hjk : j≠k) (δ : Fin 4→Int) (ho : ∀ i, δ i%2=1) (r : Fin 4→Nat) :
    twoUniform m n j k 0 δ r≤twoUniform m n j k 1 0 r := by
  obtain ⟨u,v,hu0,hu1,hv0,hv1,hcover⟩ := two_other_indices j k hjk
  obtain ⟨c,d,hcd,hbound⟩ := two_uniform_rect_upper m n j k u v hjk ⟨hu0,hu1⟩ ⟨hv0,hv1⟩ δ ho r
  rw [two_uniform_rect_centre m n j k u v hjk ⟨hu0,hu1⟩ ⟨hv0,hv1⟩ hcover]
  exact hbound.trans (two_band_weighted_centre m n hm _ _ c d (by omega) (by omega) hcd)

#print axioms binomial_band_row_filter
#print axioms two_compensator_uniform_centre

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

/-- Only the four canonical pairs remain for the analytic F-e proof. -/
def CF3FeRepresentatives : Prop :=
  ∀ a : Cube, (cfSupportMask (multiplicities a),parityBits (multiplicities a))∈
    [(111,15),(111,102),(127,15),(127,60)] →
    ∀ v : Score, v 3=0 → 0<fibre a 0 → fibre a v≤fibre a 0

/-- The non-singleton F-d obligation at the charged odd target. -/
def CF3FdTarget (x y z : Int) : Prop :=
  ∀ ns : Cube, 5<supportCount (cfSupportMask (multiplicities ns)) →
    supportCount (cfSupportMask (multiplicities ns))<8 →
    tetraWords.contains (parityBits (multiplicities ns)) →
    (∃ p : Fin 8, bit (parityBits (multiplicities ns)) p.val=1 ∧ 1<multiplicities ns p) →
    charged (multiplicities ns) x y z →
    (x+y+z)%2=1 → 0<fibre ns 0 → fibre ns (doubledTarget x y z)≤fibre ns 0

set_option maxHeartbeats 4000000 in
private theorem fe_actual_pair (ns : Cube)
    (hlo : 5<supportCount (cfSupportMask (multiplicities ns)))
    (hhi : supportCount (cfSupportMask (multiplicities ns))<8)
    (hw : tetraWords.contains (parityBits (multiplicities ns))=false)
    (hne : parityBits (multiplicities ns)≠0)
    (hfull : hasFullTetraSide ns)
    (hedge : let s:=cfSupportMask (multiplicities ns)
      sideCount s 105=2 ∨ sideCount s 105=3 ∨ sideCount s 150=2 ∨ sideCount s 150=3)
    (hc : 0<fibre ns 0) :
    (cfSupportMask (multiplicities ns),parityBits (multiplicities ns))∈residualFePairs := by
  let s := cfSupportMask (multiplicities ns)
  let w := parityBits (multiplicities ns)
  have hn : ns≠[] := by
    intro hh
    subst ns
    exact hne (by decide)
  have ha : (s,w)∈auditedCF3Pairs := (cf_real_input_audit ns hn hc).1
  have hf : fullSideMask s=true := (cf3_full_side_mask_iff ns).mpr hfull
  have hlo' : 5<supportCount s := hlo
  have hhi' : supportCount s<8 := hhi
  have hw' : tetraWords.contains w=false := hw
  have hn' : w≠0 := hne
  have hedge' : sideCount s 105=2 ∨ sideCount s 105=3 ∨ sideCount s 150=2 ∨ sideCount s 150=3 := hedge
  have hc' : (auditedCF3Cases s w)[4]?.getD false = true := by
    change ((!(tetraWords.contains w)) && decide (w≠0 ∧ 5<supportCount s ∧ supportCount s<8) &&
      decide (sideCount s 105=2 ∨ sideCount s 105=3 ∨ sideCount s 150=2 ∨ sideCount s 150=3))=true
    rw [hw',decide_eq_true (And.intro hn' (And.intro hlo' hhi')),decide_eq_true hedge']
    rfl
  unfold residualFePairs
  apply List.mem_filter.mpr
  exact ⟨ha,show ((auditedCF3Cases s w)[4]?.getD false && fullSideMask s)=true by rw [hc',hf]; rfl⟩

/-- The actual assembly uses the representative theorem after its geometric transport. -/
theorem cf3_from_fd_and_fe_representatives (x y z : Int)
    (fd : CF3FdTarget x y z) (fe : CF3FeRepresentatives)
    (xs : Cube) (hc : 0<fibre xs 0) :
    fibre xs (doubledTarget x y z)≤fibre xs 0 := by
  apply cf3_from_fd_fe x y z fd _ xs hc
  intro ns hlo hhi hw hne hfull hedge _ _ hcentre
  exact cf3_fe_from_four_representatives fe ns
    (fe_actual_pair ns hlo hhi hw hne hfull hedge hcentre)
    (doubledTarget x y z) rfl hcentre

/-- Half-cardinality formulation of the assembled reduction. -/
theorem cf3_half_cardinality_from_residuals
    (fd : ∀ x y z : Int, CF3FdTarget x y z) (fe : CF3FeRepresentatives)
    (xs : Cube) (t : Score) (ht : t 3=0) (hc : 0<fibre xs 0) :
    fibre xs t≤fibre xs 0 := by
  by_cases hv : 0<fibre xs t
  · have hh := half_cardinality_target xs t hc hv ht
    calc
      fibre xs t = fibre xs (doubledTarget (t 0/2) (t 1/2) (t 2/2)) := congrArg (fibre xs) hh
      _ ≤ fibre xs 0 := cf3_from_fd_and_fe_representatives _ _ _ (fd _ _ _) fe xs hc
  · omega

#print axioms cf3_from_fd_and_fe_representatives
#print axioms cf3_half_cardinality_from_residuals

end
end CF028


namespace CoupledOctagon

def rowCount (b c e u w x : Int) : Int :=
  max 0 (min b (min (u+c-x) (x-w+e)) -
    max (-b) (max (u-c-x) (x-w-e)) + 1)

/-- The horizontal slice is an interval of integers. Its level sets have
    three more bounds in the remaining coordinate. -/
theorem row_level (b c e u w x l : Int) (hl : 0 ≤ l) :
    l + 1 ≤ rowCount b c e u w x ↔
      l ≤ 2*b ∧ l ≤ 2*c ∧ l ≤ 2*e ∧
        max (x-u) (u-x) ≤ b+c-l ∧
        max (x-w) (w-x) ≤ b+e-l ∧
        max (2*x-u-w) (u+w-2*x) ≤ c+e-l := by
  unfold rowCount
  omega

/-- Count integers between the ceiling and floor of the doubled bounds. -/
def parityWidth (r c : Int) : Int :=
  max 0 ((c+r)/2 + (r-c)/2 + 1)

theorem parity_width (r c : Int) (hr : 0 ≤ r) :
    parityWidth r c = if c % 2 = r % 2 then r+1 else r := by
  unfold parityWidth
  split <;> omega

def cap (b r c : Int) : Int := min (2*b+1) (parityWidth r c)

theorem cap_even_radius (b r c : Int) (hr : 0 ≤ r)
    (he : r % 2 = 0) : cap b r c ≤ cap b r 0 := by
  unfold cap
  rw [parity_width r c hr, parity_width r 0 hr]
  split <;> omega

theorem cap_even_shift (b r c : Int) (hr : 0 ≤ r)
    (he : c % 2 = 0) : cap b r c = cap b r 0 := by
  unfold cap
  rw [parity_width r c hr, parity_width r 0 hr]
  simp [he]

/-- A potential gain at the first (unpaired) level is blocked by its axial cap. -/
theorem first_level_cap (b r c : Int) (hr : 0 ≤ r) (hb : b ≤ r/2) :
    cap b r c ≤ cap b r 0 := by
  unfold cap
  rw [parity_width r c hr, parity_width r 0 hr]
  split <;> split <;> omega

/-- A gain is at most one. For each later gain, the preceding level loses
    at least one, since its axial cap is no smaller. -/
theorem preceding_loss (b bprev r c : Int) (hr : 0 ≤ r) (hb : b ≤ bprev)
    (hg : cap b r 0 < cap b r c) :
    cap b r c - cap b r 0 ≤ 1 ∧ cap bprev (r+1) c + 1 ≤ cap bprev (r+1) 0 := by
  have rOdd : r % 2 = 1 := by
    by_contra hn
    have he : r % 2 = 0 := by omega
    exact (not_lt_of_ge (cap_even_radius b r c hr he)) hg
  have cOdd : c % 2 = 1 := by
    by_contra hn
    have he : c % 2 = 0 := by omega
    rw [cap_even_shift b r c hr he] at hg
    omega
  have nextEven : (r+1) % 2 = 0 := by omega
  have hn : 0 ≤ r+1 := by omega
  simp [cap, parity_width r c hr, parity_width r 0 hr, rOdd, cOdd] at hg
  simp [cap, parity_width r c hr, parity_width r 0 hr,
    parity_width (r+1) c hn, parity_width (r+1) 0 hn, rOdd, cOdd, nextEven]
  omega
def runningSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => runningSum f n + f n

/-- Sum of a sequence with each positive increment paid by its predecessor. -/
theorem paired_sum (f : Nat → Int) (h0 : f 0 ≤ 0) (h1 : ∀ i, f i ≤ 1)
    (hp : ∀ i, 0 < f (i+1) → f i ≤ -1) (n : Nat) :
    runningSum f n ≤ 0 := by
  have aux (n : Nat) : runningSum f (n+1) ≤ 0 ∧
      (f n ≤ -1 → runningSum f (n+1) ≤ -1) := by
    induction n with
    | zero =>
      simp only [runningSum]
      omega
    | succ n ih =>
      rw [runningSum]
      have h := h1 (n+1)
      by_cases hg : 0 < f (n+1)
      · have hb := ih.2 (hp n hg)
        omega
      · have hb := ih.1
        omega
  cases n with
  | zero => simp [runningSum]
  | succ n => exact (aux n).1

theorem midpoints_axial_cap (a b c d k : Int) :
    min (a+c-k) (b+d-k) ≤ ((a+b-k)+(c+d-k))/2 := by
  omega

theorem mixed_axial_cap (a b c j k : Int) (hjk : 0 ≤ j+k) :
    min (a+b-k) (a+c-k) ≤ ((j+2*a)+(b+c-k))/2 := by
  omega

/-- Integer rounding from a doubled (half-integer) positive threshold.
    p = 2P, z = 2 times the threshold, so z ≤ 2p means threshold ≤ 2P. -/
theorem offset_nonnegative (p z : Int) (hz : z ≤ 2*p) :
    0 ≤ (p-z)/2 + (z+3)/4 := by
  omega

/-- All four corners belong to D₂ in the sole parity configuration
    where the shifted diagonal rectangle can gain a point. -/
theorem gained_corners (u w c d : Int) (hc : (c+d) % 2 = 1)
    (hu : (u+w) % 2 = 1) :
    (u+c+w+d) % 2 = 0 ∧ (u+c+w-d) % 2 = 0 ∧
    (u-c+w+d) % 2 = 0 ∧ (u-c+w-d) % 2 = 0 := by
  omega

#print axioms row_level
#print axioms parity_width
#print axioms cap_even_radius
#print axioms cap_even_shift
#print axioms first_level_cap
#print axioms preceding_loss
#print axioms paired_sum
#print axioms midpoints_axial_cap
#print axioms mixed_axial_cap
#print axioms offset_nonnegative
#print axioms gained_corners

theorem cap_difference (b r c : Int) (hr : 0 ≤ r) :
    cap b r c - cap b r 0 ≤ 1 := by
  unfold cap
  rw [parity_width r c hr, parity_width r 0 hr]
  split <;> split <;> omega

theorem runningSum_sub (g h : Nat → Int) (n : Nat) :
    runningSum (fun i => g i - h i) n = runningSum g n - runningSum h n := by
  induction n with
  | zero => simp [runningSum]
  | succ n ih =>
    simp only [runningSum, ih]
    omega

/-- Level counts bounded by the shifted interval caps are compared with
    the exact centred caps. The finite window of levels is 0 through N-1. -/
theorem finite_level_compensation (b g : Nat → Int) (r c : Int) (N : Nat)
    (hR : ∀ i : Nat, i < N → 0 ≤ r-(i : Int))
    (hB : ∀ i : Nat, i+1 < N → b (i+1) ≤ b i)
    (hG : ∀ i : Nat, i < N → g i ≤ cap (b i) (r-(i : Int)) c)
    (hFirst : r % 2 = 0 ∨ c % 2 = 0 ∨ b 0 ≤ r/2) :
    runningSum g N ≤ runningSum (fun i => cap (b i) (r-(i : Int)) 0) N := by
  let base : Nat → Int := fun i => cap (b i) (r-(i : Int)) 0
  let f : Nat → Int := fun i => if i < N then g i - base i else 0
  have h0 : f 0 ≤ 0 := by
    by_cases hz : 0 < N
    · have h := hG 0 hz
      have hr : 0 ≤ r := by simpa using hR 0 hz
      have hc : cap (b 0) r c ≤ cap (b 0) r 0 := by
        rcases hFirst with he | he | hb
        · exact cap_even_radius (b 0) r c hr he
        · exact le_of_eq (cap_even_shift (b 0) r c hr he)
        · exact first_level_cap (b 0) r c hr hb
      simp only [f, if_pos hz, base, Nat.cast_zero, sub_zero] at *
      omega
    · simp [f, hz]
  have h1 (i : Nat) : f i ≤ 1 := by
    by_cases hi : i < N
    · have h := hG i hi
      have hc := cap_difference (b i) (r-(i : Int)) c (hR i hi)
      simp only [f, if_pos hi, base]
      omega
    · simp [f, hi]
  have hp (i : Nat) (hg : 0 < f (i+1)) : f i ≤ -1 := by
    by_cases hi : i+1 < N
    · have hj : i < N := by omega
      simp only [f, if_pos hi, base] at hg
      have h := hG (i+1) hi
      have hg' : cap (b (i+1)) (r-((i+1 : Nat) : Int)) 0 <
          cap (b (i+1)) (r-((i+1 : Nat) : Int)) c := by omega
      have hl := (preceding_loss (b (i+1)) (b i) (r-((i+1 : Nat) : Int)) c
        (hR (i+1) hi) (hB i hi) hg').2
      have he : r-((i+1 : Nat) : Int)+1 = r-(i : Int) := by omega
      rw [he] at hl
      have hgi := hG i hj
      simp only [f, if_pos hj, base]
      omega
    · simp [f, hi] at hg
  have agreement (n : Nat) (hn : n ≤ N) :
      runningSum f n = runningSum (fun i => g i - base i) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hlt : n < N := by omega
      simp only [runningSum, f, if_pos hlt, ih (by omega)]
  have total := paired_sum f h0 h1 hp N
  rw [agreement N le_rfl, runningSum_sub] at total
  dsimp [base] at total
  omega

#print axioms finite_level_compensation

def axialCap (a b c e j : Int) : Int := min a (min (b+c-j) (b+e-j))

def levelLo (a b c e u w j : Int) : Int :=
  max (-a) (max (u-(b+c-j)) (max (w-(b+e-j)) (-((c+e-j-u-w)/2))))

def levelHi (a b c e u w j : Int) : Int :=
  min a (min (u+(b+c-j)) (min (w+(b+e-j)) ((u+w+c+e-j)/2)))

def levelCount (a b c e u w j : Int) : Int :=
  max 0 (levelHi a b c e u w j - levelLo a b c e u w j + 1)

private theorem clipped_le (lo hi left right : Int) (hl : left ≤ lo) (hh : hi ≤ right) :
    max 0 (hi-lo+1) ≤ max 0 (right-left+1) := by
  omega

theorem level_count_bound (a b c e u w j : Int) (ha : 0 ≤ a)
    (hc : 0 ≤ b+c-j) (he : 0 ≤ b+e-j) :
    levelCount a b c e u w j ≤ cap (axialCap a b c e j) (c+e-j) (u+w) := by
  let L := levelLo a b c e u w j
  let H := levelHi a b c e u w j
  have ha' := clipped_le L H (-a) a (by unfold L levelLo; omega) (by unfold H levelHi; omega)
  have hc' := clipped_le L H (u-(b+c-j)) (u+(b+c-j))
    (by unfold L levelLo; omega) (by unfold H levelHi; omega)
  have he' := clipped_le L H (w-(b+e-j)) (w+(b+e-j))
    (by unfold L levelLo; omega) (by unfold H levelHi; omega)
  have hq := clipped_le L H (-((c+e-j-(u+w))/2)) (((u+w)+(c+e-j))/2)
    (by unfold L levelLo; omega) (by unfold H levelHi; omega)
  unfold cap
  apply le_min
  · change max 0 (H-L+1) ≤ 2*axialCap a b c e j+1
    unfold axialCap
    omega
  · unfold parityWidth
    change max 0 (H-L+1) ≤ _
    omega

theorem center_level_exact (a b c e j : Int) (ha : 0 ≤ a)
    (hc : 0 ≤ b+c-j) (he : 0 ≤ b+e-j) (hq : 0 ≤ c+e-j) :
    levelCount a b c e 0 0 j = cap (axialCap a b c e j) (c+e-j) 0 := by
  let v := min (axialCap a b c e j) ((c+e-j)/2)
  have hlo : levelLo a b c e 0 0 j = -v := by
    unfold levelLo v axialCap
    omega
  have hhi : levelHi a b c e 0 0 j = v := by
    unfold levelHi v axialCap
    omega
  unfold levelCount cap parityWidth
  rw [hlo, hhi]
  unfold v axialCap
  omega

theorem runningSum_congr (f g : Nat → Int) (N : Nat)
    (h : ∀ i : Nat, i < N → f i = g i) :
    runningSum f N = runningSum g N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [runningSum, runningSum, h N (by omega), ih]
    intro i hi
    exact h i (by omega)

/-- Exact sum of the level counts of the four intersecting strips. -/
theorem octagon_count (a b c e u w : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (he : 0 ≤ e)
    (hs : (u+w)%2 = 0 ∨ (c+e)%2 = 0 ∨ 2*a ≤ c+e) :
    let N := (2*min b (min c e)).toNat + 1
    runningSum (fun j => levelCount a b c e u w j) N ≤
      runningSum (fun j => levelCount a b c e 0 0 j) N := by
  dsimp only
  let N := (2*min b (min c e)).toNat + 1
  change runningSum (fun j => levelCount a b c e u w j) N ≤ _
  have bound (j : Nat) (hj : j < N) : (j : Int) ≤ 2*min b (min c e) := by
    unfold N at hj
    omega
  have h := finite_level_compensation (fun j => axialCap a b c e j)
      (fun j => levelCount a b c e u w j) (c+e) (u+w) N
      (by intro j hj; have h := bound j hj; omega)
      (by
        intro j hj
        change min a (min (b+c-((j+1 : Nat):Int)) (b+e-((j+1 : Nat):Int)))
          ≤ min a (min (b+c-(j:Int)) (b+e-(j:Int)))
        omega)
      (by
        intro j hj
        have h := bound j hj
        exact level_count_bound a b c e u w j ha (by omega) (by omega))
      (by
        rcases hs with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · right; right
          change min a (min (b+c-(0:Nat)) (b+e-(0:Nat))) ≤ (c+e)/2
          exact le_trans (min_le_left _ _) (by omega))
  have eq := runningSum_congr (fun j => cap (axialCap a b c e j) (c+e-(j:Int)) 0)
    (fun j => levelCount a b c e 0 0 j) N (by
      intro j hj
      have h := bound j hj
      exact (center_level_exact a b c e j ha (by omega) (by omega) (by omega)).symm)
  exact le_trans h (le_of_eq eq)

#print axioms level_count_bound
#print axioms center_level_exact
#print axioms octagon_count

end CoupledOctagon

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

private def quadLayer (q : Fin 4→Nat) (f : (Fin 4→Nat)→Nat) : Nat :=
  sumN (List.range (q 0+1)) (fun a=>sumN (List.range (q 1+1)) (fun b=>
    sumN (List.range (q 2+1)) (fun c=>sumN (List.range (q 3+1)) (fun d=>
      f (radiusFour a b c d)))))

private theorem quad_layer_exchange {α : Type} (xs : List α) (q : Fin 4→Nat)
    (f : α→(Fin 4→Nat)→Nat) :
    sumN xs (fun x=>quadLayer q (f x))=quadLayer q (fun r=>sumN xs (fun x=>f x r)) := by
  unfold quadLayer
  simp_rw [layer_sum_swap xs (List.range (q 0+1)),layer_sum_swap xs (List.range (q 1+1)),
    layer_sum_swap xs (List.range (q 2+1)),layer_sum_swap xs (List.range (q 3+1))]

private theorem quad_layer_scale (q : Fin 4→Nat) (z : Nat) (f : (Fin 4→Nat)→Nat) :
    quadLayer q (fun r=>z*f r)=z*quadLayer q f := by
  simp [quadLayer,layer_sum_mul_left]

private theorem quad_layer_mono (q : Fin 4→Nat) (f g : (Fin 4→Nat)→Nat)
    (h : ∀ r, f r≤g r) : quadLayer q f≤quadLayer q g := by
  unfold quadLayer
  apply sumN_mono
  intro a _
  apply sumN_mono
  intro b _
  apply sumN_mono
  intro c _
  apply sumN_mono
  intro d _
  exact h _

private def quadDrop (q r : Fin 4→Nat) : Nat := product4 (fun i=>oddLayerDrop (q i) (r i))

private def layerInside4 (e : Fin 4→Int) (r : Fin 4→Nat) : Prop :=
  ∀ i, |e i|≤2*(r i:Int)+1

private instance (e : Fin 4→Int) (r : Fin 4→Nat) : Decidable (layerInside4 e r) := by
  unfold layerInside4
  infer_instance

private theorem product_odd_four_layers (q : Fin 4→Nat) (e : Fin 4→Int)
    (ho : ∀ i, e i%2=1) :
    product4 (fun i=>signedRowWeight (2*q i+1) (e i))=
      quadLayer q (fun r=>if layerInside4 e r then quadDrop q r else 0) := by
  let f := fun i : Fin 4=>fun r : Nat=>if |e i|≤2*(r:Int)+1 then oddLayerDrop (q i) r else 0
  let R := fun i : Fin 4=>List.range (q i+1)
  have he (i : Fin 4) : signedRowWeight (2*q i+1) (e i)=sumN (R i) (f i) :=
    signed_odd_row_layers _ _ (ho i)
  have hprod :
      product4 (fun i=>sumN (R i) (f i))=
      sumN (R 0) (fun a=>sumN (R 1) (fun b=>sumN (R 2) (fun c=>sumN (R 3) (fun d=>
        f 0 a*f 1 b*f 2 c*f 3 d)))) := by
    simp only [product4,layer_sum_mul_left,layer_sum_mul_right]
  simp only [he]
  rw [hprod]
  unfold quadLayer
  apply congrArg (sumN (R 0)); funext a
  apply congrArg (sumN (R 1)); funext b
  apply congrArg (sumN (R 2)); funext c
  apply congrArg (sumN (R 3)); funext d
  obtain ⟨h0,h1,h2,h3⟩ := radius_four_eq a b c d
  by_cases hh : layerInside4 e (radiusFour a b c d)
  · have ha := hh 0
    have hb := hh 1
    have hc := hh 2
    have hd := hh 3
    rw [h0] at ha; rw [h1] at hb; rw [h2] at hc; rw [h3] at hd
    simp only [f,if_pos ha,if_pos hb,if_pos hc,if_pos hd,if_pos hh,quadDrop,product4,h0,h1,h2,h3]
  · have hnot : ∃ i, ¬|e i|≤2*(radiusFour a b c d i:Int)+1 := by
      exact not_forall.mp hh
    obtain ⟨i,hi⟩ := hnot
    dsimp only
    rw [if_neg hh]
    rcases finFour i with rfl|rfl|rfl|rfl
    · rw [h0] at hi; simp [f,hi]
    · rw [h1] at hi; simp [f,hi]
    · rw [h2] at hi; simp [f,hi]
    · rw [h3] at hi; simp [f,hi]

private def twoRowDeviation (j k : Fin 4) (δ : Fin 4→Int) (t s : Int) (i : Fin 4) : Int :=
  tetraCompSign j i*t+tetraCompSign k i*s-δ i

private def twoCompProduct (m n : Nat) (j k : Fin 4) (p : Int)
    (δ : Fin 4→Int) (q : Fin 4→Nat) : Nat :=
  sumN (integerWindow (-(n:Int)) (2*n+1)) (fun s=>evenRowWeight n s*
    sumN (integerWindow (-(m:Int)) (2*m+1)) (fun t=>
      if (t+s)%2=p then evenRowWeight m t*product4
          (fun i=>signedRowWeight (2*q i+1) (twoRowDeviation j k δ t s i))
      else 0))

private theorem two_row_parity (j k : Fin 4) (δ : Fin 4→Int) (t s : Int) (i : Fin 4) :
    twoRowDeviation j k δ t s i%2=(t+s-δ i)%2 := by
  unfold twoRowDeviation tetraCompSign
  split <;> split <;> simp only [one_mul,neg_one_mul] <;> omega

private theorem two_comp_expansion (m n : Nat) (j k : Fin 4) (δ : Fin 4→Int)
    (q : Fin 4→Nat) (p : Int) (ho : ∀ i, (p-δ i)%2=1) :
    twoCompProduct m n j k p δ q=
      quadLayer q (fun r=>quadDrop q r*twoUniform m n j k p δ r) := by
  let T := integerWindow (-(m:Int)) (2*m+1)
  let S := integerWindow (-(n:Int)) (2*n+1)
  let atom := fun s t : Int=>if (t+s)%2=p then evenRowWeight m t*product4
        (fun i=>signedRowWeight (2*q i+1) (twoRowDeviation j k δ t s i)) else 0
  let clipped := fun s t : Int=>fun r : Fin 4→Nat=>
    if (t+s)%2=p ∧ layerInside4 (twoRowDeviation j k δ t s) r then evenRowWeight m t else 0
  have hh (s t : Int) : atom s t=quadLayer q (fun r=>quadDrop q r*clipped s t r) := by
    by_cases h : (t+s)%2=p
    · have hp (i : Fin 4) : twoRowDeviation j k δ t s i%2=1 := by
        rw [two_row_parity]
        have hi := ho i
        omega
      simp only [atom,if_pos h,product_odd_four_layers q _ hp]
      rw [←quad_layer_scale]
      apply congrArg (quadLayer q)
      funext r
      by_cases hbox : layerInside4 (twoRowDeviation j k δ t s) r
      · simp only [clipped,if_pos hbox,if_pos (And.intro h hbox),if_true,Nat.mul_comm]
      · simp [clipped,hbox]
    · simp [atom,clipped,h,quadLayer,layer_sum_const]
  have hs (s : Int) :
      evenRowWeight n s*sumN T (atom s)=
        quadLayer q (fun r=>quadDrop q r*(evenRowWeight n s*sumN T (fun t=>clipped s t r))) := by
    rw [show atom s=(fun t=>quadLayer q (fun r=>quadDrop q r*clipped s t r)) from funext (hh s)]
    rw [quad_layer_exchange]
    simp only [layer_sum_mul_left]
    rw [←quad_layer_scale]
    apply congrArg (quadLayer q)
    funext r
    ac_rfl
  change sumN S (fun s=>evenRowWeight n s*sumN T (atom s))=_
  rw [show (fun s=>evenRowWeight n s*sumN T (atom s))=
    (fun s=>quadLayer q (fun r=>quadDrop q r*(evenRowWeight n s*sumN T (fun t=>clipped s t r)))) from funext hs]
  rw [quad_layer_exchange]
  simp only [layer_sum_mul_left]
  apply congrArg (quadLayer q); funext r
  unfold twoUniform
  congr 1

theorem two_compensator_product_centre (m n : Nat) (hm : 0<m) (j k : Fin 4)
    (hjk : j≠k) (δ : Fin 4→Int) (ho : ∀ i, δ i%2=1) (q : Fin 4→Nat) :
    twoCompProduct m n j k 0 δ q ≤ twoCompProduct m n j k 1 0 q := by
  rw [two_comp_expansion m n j k δ q 0 (by intro i; have h := ho i; omega)]
  rw [two_comp_expansion m n j k 0 q 1 (by intro i; rfl)]
  apply quad_layer_mono
  intro r
  exact Nat.mul_le_mul_left _ (two_compensator_uniform_centre m n hm j k hjk δ ho r)

private theorem two_compensator_fibre_product (a b c : Cube)
    (w : Fin 256) (hw : tetraWords.contains w.val) (j k : Fin 4) (m n : Nat)
    (q : Fin 4→Nat)
    (ha : ∀ i, multiplicities a (tetraProfile w.val i)=((2*q i+1:Nat):Int))
    (hao : ∀ v : Fin 8, bit w.val v.val=0 → multiplicities a v=0)
    (hb : multiplicities b (singletonOpposite w.val j)=2*(m:Int))
    (hbo : ∀ v≠singletonOpposite w.val j, multiplicities b v=0)
    (hc : multiplicities c (singletonOpposite w.val k)=2*(n:Int))
    (hco : ∀ v≠singletonOpposite w.val k, multiplicities c v=0)
    (v : Score) (hv : ∀ i, tetraTwiceCoord w.val v i%2=0)
    (p : Int) (hp : p=0 ∨ p=1) (hphase : ∀ i,(p-tetraTwiceCoord w.val v i/2)%2=1) :
    fibre (c++(b++a)) v =
      twoCompProduct m n j k p (fun i=>tetraTwiceCoord w.val v i/2) q := by
  let δ := fun i=>tetraTwiceCoord w.val v i/2
  let C := fun s=>v-moment (compDeviation (singletonOpposite w.val k) s)
  let V := fun t s=>C s-moment (compDeviation (singletonOpposite w.val j) t)
  have hcoord (t s : Int) (i : Fin 4) :
      tetraTwiceCoord w.val (V t s) i=
        tetraTwiceCoord w.val v i-2*s*tetraCompSign k i-2*t*tetraCompSign j i := by
    dsimp [V,C]
    rw [tetra_twice_coord_sub,tetra_twice_coord_sub,comp_moment_coords w hw,comp_moment_coords w hw]
    rfl
  have hrow (t s : Int) : fibre a (V t s)=
      product4 (fun i=>signedRowWeight (2*q i+1) (twoRowDeviation j k δ t s i)) := by
    have hh (i : Fin 4) : tetraTwiceCoord w.val (V t s) i%2=0 := by
      rw [hcoord]
      have h := hv i
      unfold tetraCompSign
      split <;> split <;> omega
    rw [signed_tetra_row_product a w hw _ ha hao _ hh]
    congr 1
    funext i
    rw [hcoord]
    have he : (tetraTwiceCoord w.val v i-2*s*tetraCompSign k i-2*t*tetraCompSign j i)/2=
        -twoRowDeviation j k δ t s i := by
      have hh := hv i
      unfold twoRowDeviation tetraCompSign δ
      split <;> split <;> omega
    rw [he,signed_row_symmetric]
  have hzero (t s : Int) (hn : (t+s)%2≠p) : fibre a (V t s)=0 := by
    have hh := hphase 0
    have hi : twoRowDeviation j k δ t s 0%2≠1 := by
      rw [two_row_parity]
      change (p-δ 0)%2=1 at hh
      rcases hp with he|he <;> omega
    rw [hrow]
    simp [product4,signed_row_wrong_phase _ _ hi]
  rw [single_compensator_convolution (b++a) c _ n hc hco]
  unfold twoCompProduct
  apply congrArg (sumN (integerWindow (-(n:Int)) (2*n+1)))
  funext s
  change evenRowWeight n s*fibre (b++a) (C s)=_
  rw [single_compensator_convolution a b _ m hb hbo]
  congr 1
  apply congrArg (sumN (integerWindow (-(m:Int)) (2*m+1)))
  funext t
  change evenRowWeight m t*fibre a (V t s)=_
  by_cases ht : (t+s)%2=p
  · rw [if_pos ht,hrow]
  · rw [if_neg ht,hzero t s ht,Nat.mul_zero]

/-- F-d with exactly two compensators, with arbitrary positive even row sizes
and arbitrary odd multiplicities on the tetrahedron. -/
theorem two_compensator_fibre (a b c : Cube) (w : Fin 256) (hw : tetraWords.contains w.val)
    (j k : Fin 4) (hjk : j≠k) (m n : Nat) (hm : 0<m)
    (q : Fin 4→Nat)
    (ha : ∀ i, multiplicities a (tetraProfile w.val i)=((2*q i+1:Nat):Int))
    (hao : ∀ v : Fin 8, bit w.val v.val=0 → multiplicities a v=0)
    (hb : multiplicities b (singletonOpposite w.val j)=2*(m:Int))
    (hbo : ∀ v≠singletonOpposite w.val j, multiplicities b v=0)
    (hc : multiplicities c (singletonOpposite w.val k)=2*(n:Int))
    (hco : ∀ v≠singletonOpposite w.val k, multiplicities c v=0)
    (x y z : Int) (hodd : (x+y+z)%2=1) :
    fibre (c++(b++a)) (doubledTarget x y z)≤fibre (c++(b++a)) 0 := by
  let v := doubledTarget x y z
  let δ := fun i=>tetraTwiceCoord w.val v i/2
  have hδ (i : Fin 4) : δ i%2=1 := by
    have h := tetra_odd_target_phase w hw x y z hodd i
    dsimp [δ,v]
    omega
  have hv (i : Fin 4) : tetraTwiceCoord w.val v i%2=0 := by
    have h := tetra_odd_target_phase w hw x y z hodd i
    dsimp [v]
    omega
  have htarget := two_compensator_fibre_product a b c w hw j k m n q ha hao hb hbo hc hco
    v hv 0 (Or.inl rfl) (by intro i; change (0-δ i)%2=1; have := hδ i; omega)
  have hcentre := two_compensator_fibre_product a b c w hw j k m n q ha hao hb hbo hc hco
    0 (by intro i; rw [tetra_twice_coord_zero]; decide) 1 (Or.inr rfl)
    (by intro i; simp [tetra_twice_coord_zero])
  have hzero : (fun i=>tetraTwiceCoord w.val 0 i/2)=0 := by funext i; simp [tetra_twice_coord_zero]
  rw [hzero] at hcentre
  rw [htarget,hcentre]
  exact two_compensator_product_centre m n hm j k hjk δ hδ q

#print axioms two_compensator_product_centre
#print axioms two_compensator_fibre

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

private def fdSixPairs : List (Nat×Nat) := auditedCF3Pairs.filter fun (s,w)=>
  decide (supportCount s=6) && tetraWords.contains w

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem fd_six_support_certificate :
    fdSixPairs.length=12 ∧ fdSixPairs.all (fun (s,w)=>decide
      (∃ j k : Fin 4, j≠k ∧ ∀ p : Fin 8,
        bit s p.val=(if p=singletonOpposite w j ∨ p=singletonOpposite w k then 1 else bit w p.val)))=true := by
  decide

private theorem opposite_profile_injective (w : Fin 256) (hw : tetraWords.contains w.val) :
    ∀ j k : Fin 4, j≠k → singletonOpposite w.val j≠singletonOpposite w.val k := by
  rcases tetra_mask_cases w hw with h|h
  · rw [h]; decide
  · rw [h]; decide

set_option maxHeartbeats 4000000 in
/-- Dispatch from the audited six-profile F-d class to the two-compensator theorem. -/
theorem cf3_fd_six_support (xs : Cube) (x y z : Int)
    (hs : supportCount (cfSupportMask (multiplicities xs))=6)
    (hw : tetraWords.contains (parityBits (multiplicities xs)))
    (ho : (x+y+z)%2=1) (hc : 0<fibre xs 0) :
    fibre xs (doubledTarget x y z)≤fibre xs 0 := by
  let s := cfSupportMask (multiplicities xs)
  let w : Fin 256 := ⟨parityBits (multiplicities xs),parityBits_lt _⟩
  have he : xs≠[] := by
    intro hh
    subst xs
    change tetraWords.contains 0=true at hw
    contradiction
  have hp : (s,w.val)∈auditedCF3Pairs := (cf_real_input_audit xs he hc).1
  have hmem : (s,w.val)∈fdSixPairs := by
    refine List.mem_filter.mpr ⟨hp,?_⟩
    change (decide (supportCount s=6) && tetraWords.contains w.val)=true
    have hh : supportCount s=6 := hs
    have hw' : tetraWords.contains w.val=true := hw
    rw [hw',decide_eq_true hh]
    rfl
  have hshape : ∃ j k : Fin 4, j≠k ∧ ∀ p : Fin 8,
        bit s p.val=(if p=singletonOpposite w.val j ∨ p=singletonOpposite w.val k then 1 else bit w.val p.val) :=
    of_decide_eq_true (List.all_eq_true.mp fd_six_support_certificate.2 _ hmem)
  obtain ⟨j,k,hjk,hmask⟩ := hshape
  let u := singletonOpposite w.val j
  let v := singletonOpposite w.val k
  have huv : u≠v := opposite_profile_injective w hw j k hjk
  have hu : bit w.val u.val=0 := k2_opp_bit w hw j
  have hv : bit w.val v.val=0 := k2_opp_bit w hw k
  let a := xs.filter (fun p=>decide (bit w.val p.val=1))
  let b := xs.filter (fun p=>decide (p=u))
  let c := xs.filter (fun p=>decide (p=v))
  have hA (p : Fin 8) : multiplicities a p=if bit w.val p.val=1 then multiplicities xs p else 0 := by
    simpa [a] using filter_multiplicities xs (fun p=>decide (bit w.val p.val=1)) p
  have hB (p : Fin 8) : multiplicities b p=if p=u then multiplicities xs p else 0 := by
    simpa [b] using filter_multiplicities xs (fun p=>decide (p=u)) p
  have hC (p : Fin 8) : multiplicities c p=if p=v then multiplicities xs p else 0 := by
    simpa [c] using filter_multiplicities xs (fun p=>decide (p=v)) p
  have hperm : (c++(b++a)).Perm xs := by
    apply List.perm_iff_count.mpr
    intro p
    apply Int.ofNat_inj.mp
    rw [multiplicities_count,multiplicities_count,multiplicities_append,multiplicities_append,
      Pi.add_apply,Pi.add_apply,hA,hB,hC]
    by_cases hpu : p=u
    · subst p
      simp [hu,huv]
    · by_cases hpv : p=v
      · subst p; simp [hv,hpu]
      · by_cases h1 : bit w.val p.val=1
        · simp [hpu,hpv,h1]
        · have hb := bits_range w.val p.val
          have h0 : bit w.val p.val=0 := by omega
          have hc0 := hmask p
          change bit s p.val=(if p=u ∨ p=v then 1 else bit w.val p.val) at hc0
          simp [hpu,hpv,h0] at hc0
          have hz := zero_multiplicity_of_mask_zero xs p hc0
          simp [hpu,hpv,h1,hz]
  have hpos (p : Fin 8) (hp : bit s p.val=1) : 0<multiplicities xs p := by
    have he := cf_support_mask_at (multiplicities xs) p
    change (bit s p.val:Int)=_ at he
    rw [hp] at he
    split at he <;> omega
  have hposu : 0<multiplicities xs u := by apply hpos; rw [hmask]; simp [u]
  have hposv : 0<multiplicities xs v := by apply hpos; rw [hmask]; simp [v]
  let m := (multiplicities xs u/2).toNat
  let n := (multiplicities xs v/2).toNat
  let q := fun i=>((multiplicities a (tetraProfile w.val i))/2).toNat
  have hpar (p : Fin 8) : multiplicities xs p%2=(bit w.val p.val:Int) := (parityBits_at _ p).symm
  have hpb := hpar u
  have hpc := hpar v
  rw [hu] at hpb
  rw [hv] at hpc
  have hm : 0<m := by dsimp [m]; omega
  have hmb : multiplicities b u=2*(m:Int) := by rw [hB,if_pos rfl]; dsimp [m]; omega
  have hnc : multiplicities c v=2*(n:Int) := by rw [hC,if_pos rfl]; dsimp [n]; omega
  have hAo (p : Fin 8) (hp : bit w.val p.val=0) : multiplicities a p=0 := by rw [hA,if_neg (by omega)]
  have hAq (i : Fin 4) : multiplicities a (tetraProfile w.val i)=((2*q i+1:Nat):Int) := by
    have hh := tetraProfile_inside w hw i
    have he := hpar (tetraProfile w.val i)
    rw [hh] at he
    have hn' := multiplicities_nonneg xs (tetraProfile w.val i)
    dsimp [q]
    rw [hA,if_pos hh]
    omega
  have hres := two_compensator_fibre a b c w hw j k hjk m n hm q hAq hAo
    hmb (fun p hp=>by rw [hB,if_neg hp]) hnc (fun p hp=>by rw [hC,if_neg hp]) x y z ho
  simpa only [fibre,signed_perm (hperm.map cubeScore)] using hres

/-- The outstanding F-d obligation involves three compensators. -/
def CF3FdThreeTarget (x y z : Int) : Prop :=
  ∀ ns : Cube, supportCount (cfSupportMask (multiplicities ns))=7 →
    tetraWords.contains (parityBits (multiplicities ns)) →
    (∃ p : Fin 8, bit (parityBits (multiplicities ns)) p.val=1 ∧ 1<multiplicities ns p) →
    charged (multiplicities ns) x y z →
    (x+y+z)%2=1 → 0<fibre ns 0 → fibre ns (doubledTarget x y z)≤fibre ns 0

/-- The remaining global proof consists of the three-compensator F-d case
and the four F-e representatives. -/
theorem cf3_from_three_comp_and_fe_representatives (x y z : Int)
    (fd : CF3FdThreeTarget x y z) (fe : CF3FeRepresentatives)
    (xs : Cube) (hc : 0<fibre xs 0) :
    fibre xs (doubledTarget x y z)≤fibre xs 0 := by
  apply cf3_from_fd_and_fe_representatives x y z _ fe xs hc
  intro ns hlo hhi hw hm hch ho hn
  by_cases hs : supportCount (cfSupportMask (multiplicities ns))=6
  · exact cf3_fd_six_support ns x y z hs hw ho hn
  · exact fd ns (by omega) hw hm hch ho hn

#print axioms fd_six_support_certificate
#print axioms cf3_fd_six_support
#print axioms cf3_from_three_comp_and_fe_representatives

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

private def bandIndicator (b c e u w x y : Int) : Nat :=
  if |y|≤b ∧ |x+y-u|≤c ∧ |x-y-w|≤e then 1 else 0

/-- Actual lattice count in four finite bands. -/
def octagonMass (a b c e u w : Int) : Nat :=
  sumN (integerWindow (-a) (2*a+1).toNat) (fun x=>
    sumN (integerWindow (-b) (2*b+1).toNat) (bandIndicator b c e u w x))

private theorem interval_indicator_sum (xs : List Int) (lo hi : Int) (hd : xs.Nodup)
    (h : ∀ t, lo≤t → t≤hi → t∈xs) :
    sumN xs (fun t=>if lo≤t ∧ t≤hi then 1 else 0)=(hi-lo+1).toNat := by
  let ns := integerWindow lo (hi-lo+1).toNat
  have hns (t : Int) : t∈ns ↔ lo≤t ∧ t≤hi := by
    change t∈integerWindow lo _ ↔ _
    rw [mem_integer_window]
    omega
  have hn : sumN ns (fun _=>1)=(hi-lo+1).toNat := by
    rw [layer_sum_const,window_length,Nat.mul_one]
  rw [←hn]
  apply Nat.le_antisymm
  · apply layer_sum_subset _ _ _ _ hd
    intro t ht hv
    by_cases ht' : lo≤t ∧ t≤hi
    · exact ⟨(hns t).mpr ht', by simp [ht']⟩
    · exact False.elim (hv (if_neg ht'))
  · apply layer_sum_subset _ _ _ _ (layer_window_nodup _ _)
    intro t ht _
    obtain ⟨hl,hh⟩ := (hns t).mp ht
    exact ⟨h t hl hh,by simp [hl,hh]⟩

private theorem band_row_exact (b c e u w x : Int) :
    (sumN (integerWindow (-b) (2*b+1).toNat) (bandIndicator b c e u w x):Int)=
      CoupledOctagon.rowCount b c e u w x := by
  let lo := max (-b) (max (u-c-x) (x-w-e))
  let hi := min b (min (u+c-x) (x-w+e))
  have h (y : Int) : (|y|≤b ∧ |x+y-u|≤c ∧ |x-y-w|≤e) ↔ lo≤y ∧ y≤hi := by
    simp only [abs_le]
    dsimp [lo,hi]
    omega
  unfold bandIndicator CoupledOctagon.rowCount
  simp_rw [h]
  rw [interval_indicator_sum _ lo hi (layer_window_nodup _ _)]
  · change ((hi-lo+1).toNat:Int)=max 0 (hi-lo+1)
    omega
  · intro y hl hh
    rw [mem_integer_window]
    dsimp [lo,hi] at hl hh
    omega

set_option maxHeartbeats 1500000 in
private theorem octagon_level_exact (a b c e u w : Int) (j : Nat)
    (hj : (j:Int)≤2*min b (min c e)) :
    (sumN (integerWindow (-a) (2*a+1).toNat)
      (fun x=>if (j:Int)+1≤CoupledOctagon.rowCount b c e u w x then 1 else 0):Int)
    = CoupledOctagon.levelCount a b c e u w j := by
  let lo := CoupledOctagon.levelLo a b c e u w j
  let hi := CoupledOctagon.levelHi a b c e u w j
  let xs := integerWindow (-a) (2*a+1).toNat
  have hcore (x : Int) : x∈xs →
      ((j:Int)+1≤CoupledOctagon.rowCount b c e u w x ↔ lo≤x ∧ x≤hi) := by
    intro hx
    change x∈integerWindow _ _ at hx
    rw [mem_integer_window] at hx
    have hrow := CoupledOctagon.row_level b c e u w x (j:Int) (by omega)
    rw [hrow]
    simp only [lo,hi,CoupledOctagon.levelLo,CoupledOctagon.levelHi,max_le_iff,le_min_iff]
    omega
  have hsum : sumN xs (fun x=>if (j:Int)+1≤CoupledOctagon.rowCount b c e u w x then 1 else 0)
    =sumN xs (fun x=>if lo≤x ∧ x≤hi then 1 else 0) := by
    apply Nat.le_antisymm <;> apply sumN_mono <;> intro x hx <;>
      simp only [hcore x hx,le_refl]
  change ((sumN xs _):Int)=max 0 (hi-lo+1)
  rw [hsum,interval_indicator_sum _ lo hi (layer_window_nodup _ _)]
  · omega
  · intro x hl hh
    change x∈integerWindow _ _
    rw [mem_integer_window]
    dsimp [lo,hi,CoupledOctagon.levelLo,CoupledOctagon.levelHi] at hl hh
    omega

private theorem cast_sumN_levels (f : Nat→Nat) (g : Nat→Int) (n : Nat)
    (h : ∀ j<n, (f j:Int)=g j) :
    (sumN (List.range n) f:Int)=CoupledOctagon.runningSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [window_range_append_value,Nat.cast_add,CoupledOctagon.runningSum]
    rw [ih (fun j hj=>h j (by omega)),h n (by omega)]

theorem octagon_mass_levels (a b c e u w : Int) (hb : 0≤b) (hc : 0≤c) (he : 0≤e) :
    (octagonMass a b c e u w:Int)=
      CoupledOctagon.runningSum (fun j=>CoupledOctagon.levelCount a b c e u w j)
        ((2*min b (min c e)).toNat+1) := by
  let N := (2*min b (min c e)).toNat+1
  let xs := integerWindow (-a) (2*a+1).toNat
  let row := fun x=>sumN (integerWindow (-b) (2*b+1).toNat) (bandIndicator b c e u w x)
  let term := fun (x : Int) (j : Nat)=>if j<row x then 1 else 0
  have hr (x : Int) : row x≤N := by
    by_contra! h
    have hrow := band_row_exact b c e u w x
    change (row x:Int)=_ at hrow
    have hj : (N:Int)+1≤CoupledOctagon.rowCount b c e u w x := by omega
    obtain ⟨h1,h2,h3,_⟩ := (CoupledOctagon.row_level b c e u w x N (by omega)).mp hj
    dsimp [N] at *
    omega
  have hs : (fun x=>sumN (List.range N) (term x))=row :=
    funext fun x=>level_sum_range N (row x) (hr x)
  change (sumN xs row:Int)=_
  rw [←hs,layer_sum_swap]
  apply cast_sumN_levels
  intro j hj
  have h : (j:Int)≤2*min b (min c e) := by dsimp [N] at hj; omega
  have eq : (fun x=>term x j)=(fun x=>if (j:Int)+1≤CoupledOctagon.rowCount b c e u w x then 1 else 0) := by
    funext x
    have hh := band_row_exact b c e u w x
    change (row x:Int)=_ at hh
    have hh' : j<row x ↔ (j:Int)+1≤CoupledOctagon.rowCount b c e u w x := by omega
    simp only [term,hh']
  rw [eq]
  exact octagon_level_exact a b c e u w j h

/-- Four-band domination for actual integer points, including the compensated
case of an odd diagonal shift. -/
theorem octagon_mass_centre (a b c e u w : Int) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (he : 0≤e)
    (h : (u+w)%2=0 ∨ (c+e)%2=0 ∨ 2*a≤c+e) :
    octagonMass a b c e u w≤octagonMass a b c e 0 0 := by
  have h' := CoupledOctagon.octagon_count a b c e u w ha hb hc he h
  dsimp only at h'
  rw [←octagon_mass_levels a b c e u w hb hc he,←octagon_mass_levels a b c e 0 0 hb hc he] at h'
  omega

#print axioms octagon_mass_levels
#print axioms octagon_mass_centre

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

private def minFive (f : Fin 5→Int) : Int :=
  min (f 0) (min (f 1) (min (f 2) (min (f 3) (f 4))))

private def maxFive (f : Fin 5→Int) : Int :=
  max (f 0) (max (f 1) (max (f 2) (max (f 3) (f 4))))

private theorem finFive (i : Fin 5) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by
  have h : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 := by omega
  rcases h with h|h|h|h|h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h))))

private theorem le_min_five (f : Fin 5→Int) (t : Int) :
    t≤minFive f ↔ ∀ i, t≤f i := by
  unfold minFive
  simp only [le_min_iff]
  constructor
  · rintro ⟨h0,h1,h2,h3,h4⟩ i
    rcases finFive i with rfl|rfl|rfl|rfl|rfl <;> assumption
  · intro h
    exact ⟨h 0,h 1,h 2,h 3,h 4⟩

private theorem max_five_le (f : Fin 5→Int) (t : Int) :
    maxFive f≤t ↔ ∀ i, f i≤t := by
  unfold maxFive
  simp only [max_le_iff]
  constructor
  · rintro ⟨h0,h1,h2,h3,h4⟩ i
    rcases finFive i with rfl|rfl|rfl|rfl|rfl <;> assumption
  · intro h
    exact ⟨h 0,h 1,h 2,h 3,h 4⟩

/-- Length of the intersection of five half-open intervals on the doubled
integer line. Each interval has centre c i and radius r i. -/
def fiveWindowLength (c r : Fin 5→Int) : Nat :=
  (minFive (fun i=>c i+r i)-maxFive (fun i=>c i-r i)).toNat

/-- Pairwise radius inequalities encode a strictly positive length level exactly. -/
theorem five_window_level (c r : Fin 5→Int) (z : Nat) (hz : 0<z) :
    z≤fiveWindowLength c r ↔
      ∀ i j, |c i-c j|≤r i+r j-(z:Int) := by
  unfold fiveWindowLength
  constructor
  · intro h i j
    have ht : maxFive (fun i=>c i-r i)+(z:Int)≤minFive (fun i=>c i+r i) := by omega
    have h₁ := (max_five_le (fun i=>c i-r i) _).mp (le_refl _) i
    have h₂ := (max_five_le (fun i=>c i-r i) _).mp (le_refl _) j
    have h₃ := (le_min_five (fun i=>c i+r i) _).mp ht i
    have h₄ := (le_min_five (fun i=>c i+r i) _).mp ht j
    exact abs_le.mpr ⟨by omega,by omega⟩
  · intro h
    have ht : maxFive (fun i=>c i-r i)+(z:Int)≤minFive (fun i=>c i+r i) := by
      apply (le_min_five _ _).mpr
      intro j
      have hh := (max_five_le (fun i=>c i-r i) (c j+r j-(z:Int))).mpr (fun i=>by
        have hi := (abs_le.mp (h i j)).2
        omega)
      omega
    omega

private def fourClampLo (c r : Fin 5→Int) : Int :=
  max (c 1-r 1) (max (c 2-r 2) (max (c 3-r 3) (c 4-r 4)))

private def fourClampHi (c r : Fin 5→Int) : Int :=
  min (c 1+r 1) (min (c 2+r 2) (min (c 3+r 3) (c 4+r 4)))

/-- A reserved pair gives the five-interval length after parity cells are
combined, for any four further interval endpoints of the same phase. -/
theorem five_window_pascal (a : Nat) (c r : Fin 5→Int)
    (hc : c 0=0) (hr : r 0=2*(a:Int)+1) (lo hi : Int)
    (hp : lo%2=hi%2) (hl : fourClampLo c r=2*lo-2)
    (hh : fourClampHi c r=2*hi+2) :
    sumN (List.range (((hi-lo)/2+1).toNat))
      (fun j=>smoothBandWeight a (lo+2*(j:Int))) = fiveWindowLength c r := by
  rw [parity_window_clip _ _ _ hp]
  unfold fiveWindowLength minFive maxFive clippedLength
  change _=(min (c 0+r 0) (fourClampHi c r)-max (c 0-r 0) (fourClampLo c r)).toNat
  rw [hc,hr,hl,hh]
  congr 2 <;> omega

#print axioms five_window_level
#print axioms five_window_pascal

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

/-- Radius data for the coupled octagon at a strictly positive length level.
The first pair lies along x+y and the second along x-y. -/
structure CoupledRadii where
  p₀ : Int
  p₁ : Int
  q₀ : Int
  q₁ : Int
  floorOffset : Int
  ceilOffset : Int

private def CoupledRadii.pAnchor (g : CoupledRadii) (i : Bool) : Int :=
  g.floorOffset+2*(if i then g.p₁ else g.p₀)

private def CoupledRadii.qAnchor (g : CoupledRadii) (i : Bool) : Int :=
  g.floorOffset+2*(if i then g.q₁ else g.q₀)

private def CoupledRadii.pMid (g : CoupledRadii) : Int := g.p₀+g.p₁-g.ceilOffset
private def CoupledRadii.qMid (g : CoupledRadii) : Int := g.q₀+g.q₁-g.ceilOffset

private def CoupledRadii.cross (g : CoupledRadii) (i j : Bool) : Int :=
  (if i then g.p₁ else g.p₀)+(if j then g.q₁ else g.q₀)-g.ceilOffset

private def CoupledRadii.diagonal (g : CoupledRadii) (direction : Bool) (x : Option Bool) : Int :=
  match direction,x with
  | false,none => g.pMid
  | true,none => g.qMid
  | false,some i => g.pAnchor i
  | true,some i => g.qAnchor i

private def CoupledRadii.xCap (g : CoupledRadii) (a : Int) : Int :=
  min a (min (g.cross false true) (g.cross true false))

private def CoupledRadii.yCap (g : CoupledRadii) (b : Int) : Int :=
  min b (min (g.cross false false) (g.cross true true))

private def CoupledRadii.diagonalCentre (p₀ p₁ q₀ q₁ : Int) (direction : Bool)
    (x : Option Bool) : Int :=
  match direction,x with
  | false,none => (p₀+p₁)/2
  | true,none => (q₀+q₁)/2
  | false,some false => p₀
  | false,some true => p₁
  | true,some false => q₀
  | true,some true => q₁

/-- Any choice of the retained diagonal bands has the required parity or an
axial cap paying for the initial possible parity gain. -/
theorem coupled_radius_compensation (g : CoupledRadii) (a b p₀ p₁ q₀ q₁ : Int)
    (p q : Option Bool) (hJK : 0≤g.floorOffset+g.ceilOffset)
    (h₀ : p₀%2=q₀%2) (h₁ : p₀%2=q₁%2)
    (h₂ : p₁%2=q₀%2) (h₃ : p₁%2=q₁%2) :
    (CoupledRadii.diagonalCentre p₀ p₁ q₀ q₁ false p+
        CoupledRadii.diagonalCentre p₀ p₁ q₀ q₁ true q)%2=0 ∨
      2*g.xCap a≤g.diagonal false p+g.diagonal true q ∨
      2*g.yCap b≤g.diagonal false p+g.diagonal true q := by
  let x := g.xCap a
  let y := g.yCap b
  have hx₀ : x≤g.cross false true := le_trans (min_le_right _ _) (min_le_left _ _)
  have hx₁ : x≤g.cross true false := le_trans (min_le_right _ _) (min_le_right _ _)
  have hy₀ : y≤g.cross false false := le_trans (min_le_right _ _) (min_le_left _ _)
  have hy₁ : y≤g.cross true true := le_trans (min_le_right _ _) (min_le_right _ _)
  change _ ∨ 2*x≤_ ∨ 2*y≤_
  cases p with
  | none =>
    cases q with
    | none =>
      right; left
      dsimp [CoupledRadii.diagonal,CoupledRadii.pMid,CoupledRadii.qMid,CoupledRadii.cross] at hx₀ hx₁ ⊢
      omega
    | some j =>
      right
      have hxy : 2*min x y≤g.diagonal false none+g.diagonal true (some j) := by
        cases j <;> dsimp [CoupledRadii.diagonal,CoupledRadii.pMid,CoupledRadii.qAnchor,CoupledRadii.cross] at * <;> omega
      rcases min_choice x y with h|h
      · exact Or.inl (h ▸ hxy)
      · exact Or.inr (h ▸ hxy)
  | some i =>
    cases q with
    | none =>
      right
      have hxy : 2*min x y≤g.diagonal false (some i)+g.diagonal true none := by
        cases i <;> dsimp [CoupledRadii.diagonal,CoupledRadii.qMid,CoupledRadii.pAnchor,CoupledRadii.cross] at * <;> omega
      rcases min_choice x y with h|h
      · exact Or.inl (h ▸ hxy)
      · exact Or.inr (h ▸ hxy)
    | some j =>
      left
      cases i <;> cases j <;> dsimp [CoupledRadii.diagonalCentre] <;> omega

#print axioms coupled_radius_compensation

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

private def coupledCenters (x y p₀ p₁ q₀ q₁ : Int) (i : Fin 5) : Int :=
  if i=0 then 0 else if i=1 then 2*(x+y-p₀) else if i=2 then 2*(p₁-x-y)
  else if i=3 then 2*(x-y-q₀) else 2*(q₁-x+y)

private def coupledWindowRadii (a : Nat) (h₀ h₁ h₂ h₃ : Int) (i : Fin 5) : Int :=
  if i=0 then 2*(a:Int)+1 else if i=1 then 4*h₀ else if i=2 then 4*h₁
  else if i=3 then 4*h₂ else 4*h₃

/-- Intersection length after reserving a Pascal pair from one compensator.
The other two compensator coordinates are x and y. -/
def coupledLength (a : Nat) (h₀ h₁ h₂ h₃ x y p₀ p₁ q₀ q₁ : Int) : Nat :=
  fiveWindowLength (coupledCenters x y p₀ p₁ q₀ q₁) (coupledWindowRadii a h₀ h₁ h₂ h₃)

/-- Exact constraints for a positive threshold; radii and centres already
include the integer rounding appropriate to each direction. -/
def coupledStrips (a : Nat) (h₀ h₁ h₂ h₃ x y p₀ p₁ q₀ q₁ : Int) (z : Nat) : Prop :=
  let l := (2*(a:Int)+1-z)/2
  let k := ((z:Int)+3)/4
  let p := x+y
  let q := x-y
  (z:Int)≤4*(a:Int)+2 ∧ (z:Int)≤8*h₀ ∧ (z:Int)≤8*h₁ ∧ (z:Int)≤8*h₂ ∧ (z:Int)≤8*h₃ ∧
  |p-p₀|≤l+2*h₀ ∧ |p-p₁|≤l+2*h₁ ∧ |q-q₀|≤l+2*h₂ ∧ |q-q₁|≤l+2*h₃ ∧
  |p-(p₀+p₁)/2|≤h₀+h₁-k ∧ |q-(q₀+q₁)/2|≤h₂+h₃-k ∧
  |x-(p₀+q₁)/2|≤h₀+h₃-k ∧ |x-(p₁+q₀)/2|≤h₁+h₂-k ∧
  |y-(p₀-q₀)/2|≤h₀+h₂-k ∧ |y-(p₁-q₁)/2|≤h₁+h₃-k

set_option maxHeartbeats 1500000 in
theorem coupled_length_level (a : Nat) (h₀ h₁ h₂ h₃ x y p₀ p₁ q₀ q₁ : Int)
    (z : Nat) (hz : 0<z) (hp : p₁%2=p₀%2) (hq : q₀%2=p₀%2) (hr : q₁%2=p₀%2) :
    z≤coupledLength a h₀ h₁ h₂ h₃ x y p₀ p₁ q₀ q₁ ↔
      coupledStrips a h₀ h₁ h₂ h₃ x y p₀ p₁ q₀ q₁ z := by
  unfold coupledLength coupledStrips
  dsimp only
  rw [five_window_level _ _ z hz]
  constructor
  · intro h
    have h00 := h 0 0
    have h11 := h 1 1
    have h22 := h 2 2
    have h33 := h 3 3
    have h44 := h 4 4
    have h01 := h 0 1
    have h02 := h 0 2
    have h03 := h 0 3
    have h04 := h 0 4
    have h12 := h 1 2
    have h34 := h 3 4
    have h14 := h 1 4
    have h23 := h 2 3
    have h13 := h 1 3
    have h24 := h 2 4
    simp [coupledCenters,coupledWindowRadii,abs_le] at h00 h11 h22 h33 h44 h01 h02 h03 h04 h12 h34 h14 h23 h13 h24
    simp only [abs_le]
    exact ⟨by omega,by omega,by omega,by omega,by omega,
      ⟨by omega,by omega⟩,⟨by omega,by omega⟩,⟨by omega,by omega⟩,⟨by omega,by omega⟩,
      ⟨by omega,by omega⟩,⟨by omega,by omega⟩,⟨by omega,by omega⟩,⟨by omega,by omega⟩,
      ⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩
  · simp only [abs_le]
    rintro ⟨h00,h11,h22,h33,h44,h01,h02,h03,h04,h12,h34,h14,h23,h13,h24⟩ i j
    rcases finFive i with rfl|rfl|rfl|rfl|rfl <;>
      rcases finFive j with rfl|rfl|rfl|rfl|rfl <;>
      simp [coupledCenters,coupledWindowRadii,abs_le] <;> omega

theorem coupled_offsets_nonnegative (a : Nat) (z : Nat) (h : (z:Int)≤4*(a:Int)+2) :
    0≤(2*(a:Int)+1-z)/2+((z:Int)+3)/4 := by omega

#print axioms coupled_length_level
#print axioms coupled_offsets_nonnegative

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

private def bandWindow (a c : Int) : List Int := integerWindow (c-a) (2*a+1).toNat

private theorem mem_band_window (a c x : Int) : x∈bandWindow a c ↔ |x-c|≤a := by
  unfold bandWindow
  rw [mem_integer_window,abs_le]
  omega

private def gridMass (X Y : List Int) (P : Int→Int→Prop) [DecidableRel P] : Nat :=
  sumN X (fun x=>sumN Y (fun y=>if P x y then 1 else 0))

private theorem grid_mass_mono (X Y X' Y' : List Int) (P Q : Int→Int→Prop)
    [DecidableRel P] [DecidableRel Q] (hX : X.Nodup) (hY : Y.Nodup)
    (h : ∀ x∈X, ∀ y∈Y, P x y → x∈X' ∧ y∈Y' ∧ Q x y) :
    gridMass X Y P≤gridMass X' Y' Q := by
  unfold gridMass
  apply layer_sum_subset _ _ _ _ hX
  intro x hx hn
  have he : ∃ y∈Y, P x y := by
    by_contra hb
    apply hn
    apply Nat.le_antisymm _ (Nat.zero_le _)
    change sumN Y _≤sumN ([] : List Int) (fun _=>0)
    apply layer_sum_subset _ _ _ _ hY
    intro y hy hn
    exact False.elim (hn (if_neg (fun hp=>hb ⟨y,hy,hp⟩)))
  obtain ⟨y,hy,hpy⟩ := he
  refine ⟨(h x hx y hy hpy).1,?_⟩
  apply layer_sum_subset _ _ _ _ hY
  intro t ht hn'
  by_cases hp : P x t
  · obtain ⟨_,hm,hq⟩ := h x hx t ht hp
    exact ⟨hm,by simp [hp,hq]⟩
  · exact False.elim (hn' (if_neg hp))

private def diagonalBands (c e u w x y : Int) : Prop :=
  |x+y-u|≤c ∧ |x-y-w|≤e

private instance (c e u w : Int) : DecidableRel (diagonalBands c e u w) := by
  intro x y
  unfold diagonalBands
  infer_instance

private theorem octagon_as_grid (a b c e u w : Int) :
    octagonMass a b c e u w=gridMass (bandWindow a 0) (bandWindow b 0) (diagonalBands c e u w) := by
  unfold octagonMass gridMass bandWindow
  simp only [zero_sub]
  apply Nat.le_antisymm <;> apply sumN_mono <;> intro x hx <;>
    apply sumN_mono <;> intro y hy <;>
    have h := (mem_band_window b 0 y).mp (by simpa [bandWindow] using hy) <;>
    simp [bandIndicator,diagonalBands,show |y|≤b by simpa using h]

private theorem grid_octagon_translate (a b c e cx cy u w : Int) :
    gridMass (bandWindow a cx) (bandWindow b cy) (diagonalBands c e u w) =
      octagonMass a b c e (u-cx-cy) (w-cx+cy) := by
  rw [octagon_as_grid]
  unfold gridMass bandWindow integerWindow
  simp only [sumN_map,zero_sub]
  apply congrArg (sumN _)
  funext i
  apply congrArg (sumN _)
  funext j
  have h : diagonalBands c e u w (cx-a+(i:Int)) (cy-b+(j:Int)) ↔
      diagonalBands c e (u-cx-cy) (w-cx+cy) (-a+(i:Int)) (-b+(j:Int)) := by
    unfold diagonalBands
    simp only [abs_le]
    omega
  by_cases hp : diagonalBands c e u w (cx-a+(i:Int)) (cy-b+(j:Int))
  · rw [if_pos hp,if_pos (h.mp hp)]
  · rw [if_neg hp,if_neg (fun hh=>hp (h.mpr hh))]

private theorem octagon_mass_swap (a b c e u w : Int) :
    octagonMass a b c e u w=octagonMass b a c e u (-w) := by
  rw [octagon_as_grid,octagon_as_grid]
  unfold gridMass
  rw [layer_sum_swap]
  apply congrArg (sumN _)
  funext x
  apply congrArg (sumN _)
  funext y
  have h : diagonalBands c e u w y x ↔ diagonalBands c e u (-w) x y := by
    unfold diagonalBands
    simp only [abs_le]
    omega
  by_cases hp : diagonalBands c e u w y x
  · rw [if_pos hp,if_pos (h.mp hp)]
  · rw [if_neg hp,if_neg (fun hh=>hp (h.mpr hh))]

/-- The four-band comparison allows arbitrary integer centres for the two
axial strips and either direction as the source of the compensating cap. -/
theorem shifted_octagon_centre (a b c e cx cy u w : Int)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (he : 0≤e)
    (h : (u+w)%2=0 ∨ 2*a≤c+e ∨ 2*b≤c+e) :
    gridMass (bandWindow a cx) (bandWindow b cy) (diagonalBands c e u w) ≤
      gridMass (bandWindow a 0) (bandWindow b 0) (diagonalBands c e 0 0) := by
  rw [grid_octagon_translate,←octagon_as_grid]
  rcases h with hp|hp|hp
  · exact octagon_mass_centre _ _ _ _ _ _ ha hb hc he (Or.inl (by omega))
  · exact octagon_mass_centre _ _ _ _ _ _ ha hb hc he (Or.inr (Or.inr hp))
  · rw [octagon_mass_swap,octagon_mass_swap a b c e 0 0]
    rw [neg_zero]
    exact octagon_mass_centre _ _ _ _ _ _ hb ha hc he (Or.inr (Or.inr hp))

#print axioms shifted_octagon_centre

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

private theorem pick_three (f : Option Bool→Int) :
    ∃ i, f i=min (f none) (min (f (some false)) (f (some true))) := by
  rcases min_choice (f none) (min (f (some false)) (f (some true))) with h|h
  · exact ⟨none,h.symm⟩
  · rcases min_choice (f (some false)) (f (some true)) with h'|h'
    · exact ⟨some false,(h.trans h').symm⟩
    · exact ⟨some true,(h.trans h').symm⟩

private def CoupledRadii.axial (g : CoupledRadii) (a : Int) (direction : Bool)
    (i : Option Bool) : Int :=
  match direction,i with
  | _,none => a
  | false,some false => g.cross false true
  | false,some true => g.cross true false
  | true,some false => g.cross false false
  | true,some true => g.cross true true

private def CoupledRadii.axialCentre (p₀ p₁ q₀ q₁ : Int)
    (direction : Bool) (i : Option Bool) : Int :=
  match direction,i with
  | _,none => 0
  | false,some false => (p₀+q₁)/2
  | false,some true => (p₁+q₀)/2
  | true,some false => (p₀-q₀)/2
  | true,some true => (p₁-q₁)/2

private def CoupledRadii.diagonalCap (g : CoupledRadii) (d : Bool) : Int :=
  min (g.diagonal d none) (min (g.diagonal d (some false)) (g.diagonal d (some true)))

private def thresholdRadii (a : Nat) (z : Nat) (h₀ h₁ h₂ h₃ : Int) : CoupledRadii :=
  ⟨h₀,h₁,h₂,h₃,(2*(a:Int)+1-z)/2,((z:Int)+3)/4⟩

private def widthsAt (a z : Nat) (h₀ h₁ h₂ h₃ : Int) : Prop :=
  (z:Int)≤4*(a:Int)+2 ∧ (z:Int)≤8*h₀ ∧ (z:Int)≤8*h₁ ∧ (z:Int)≤8*h₂ ∧ (z:Int)≤8*h₃

private instance (a : Nat) (h₀ h₁ h₂ h₃ p₀ p₁ q₀ q₁ : Int) (z : Nat) :
    DecidableRel (fun x y=>coupledStrips a h₀ h₁ h₂ h₃ x y p₀ p₁ q₀ q₁ z) := by
  intro x y
  unfold coupledStrips
  dsimp only
  infer_instance

private theorem strips_to_bands (a z : Nat) (h₀ h₁ h₂ h₃ A B x y p₀ p₁ q₀ q₁ : Int)
    (hx : |x|≤A) (hy : |y|≤B)
    (h : coupledStrips a h₀ h₁ h₂ h₃ x y p₀ p₁ q₀ q₁ z) :
    let g := thresholdRadii a z h₀ h₁ h₂ h₃
    (∀ i, |x-CoupledRadii.axialCentre p₀ p₁ q₀ q₁ false i|≤g.axial A false i) ∧
    (∀ i, |y-CoupledRadii.axialCentre p₀ p₁ q₀ q₁ true i|≤g.axial B true i) ∧
    (∀ i, |x+y-CoupledRadii.diagonalCentre p₀ p₁ q₀ q₁ false i|≤g.diagonal false i) ∧
    (∀ i, |x-y-CoupledRadii.diagonalCentre p₀ p₁ q₀ q₁ true i|≤g.diagonal true i) := by
  rcases h with ⟨h0,h1,h2,h3,h4,hp₀,hp₁,hq₀,hq₁,hp,hq,hx₀,hx₁,hy₀,hy₁⟩
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> intro i <;> cases i with
  | none =>
    first | simpa [CoupledRadii.axial,CoupledRadii.axialCentre] using hx
          | simpa [CoupledRadii.axial,CoupledRadii.axialCentre] using hy
          | exact hp
          | exact hq
  | some i =>
    cases i <;>
      (first | exact hx₀ | exact hx₁ | exact hy₀ | exact hy₁ |
        exact hp₀ | exact hp₁ | exact hq₀ | exact hq₁)

private theorem centre_bands_to_strips (a z : Nat) (h₀ h₁ h₂ h₃ A B x y : Int)
    (hw : widthsAt a z h₀ h₁ h₂ h₃) :
    let g := thresholdRadii a z h₀ h₁ h₂ h₃
    |x|≤g.xCap A → |y|≤g.yCap B →
    |x+y|≤g.diagonalCap false → |x-y|≤g.diagonalCap true →
      coupledStrips a h₀ h₁ h₂ h₃ x y 0 0 0 0 z := by
  dsimp only
  intro hx hy hp hq
  obtain ⟨h0,h1,h2,h3,h4⟩ := hw
  have hx' := (le_min_iff.mp hx).2
  have hy' := (le_min_iff.mp hy).2
  change |x+y|≤min _ (min _ _) at hp
  change |x-y|≤min _ (min _ _) at hq
  have ⟨hp0,hp'⟩ := le_min_iff.mp hp
  have ⟨hp1,hp2⟩ := le_min_iff.mp hp'
  have ⟨hq0,hq'⟩ := le_min_iff.mp hq
  have ⟨hq1,hq2⟩ := le_min_iff.mp hq'
  simp only [coupledStrips,zero_add,sub_zero,Int.zero_ediv]
  exact ⟨h0,h1,h2,h3,h4,hp1,hp2,hq1,hq2,hp0,hq0,
    (le_min_iff.mp hx').1,(le_min_iff.mp hx').2,(le_min_iff.mp hy').1,(le_min_iff.mp hy').2⟩

private theorem threshold_radii_nonnegative (a z : Nat) (h₀ h₁ h₂ h₃ A B : Int)
    (hA : 0≤A) (hB : 0≤B) (hw : widthsAt a z h₀ h₁ h₂ h₃) :
    let g := thresholdRadii a z h₀ h₁ h₂ h₃
    0≤g.xCap A ∧ 0≤g.yCap B ∧ 0≤g.diagonalCap false ∧ 0≤g.diagonalCap true := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hw
  simp only [thresholdRadii,CoupledRadii.xCap,CoupledRadii.yCap,CoupledRadii.diagonalCap,
    CoupledRadii.diagonal,CoupledRadii.cross,CoupledRadii.pMid,CoupledRadii.qMid,
    CoupledRadii.pAnchor,CoupledRadii.qAnchor,if_true,if_false, Bool.false_eq_true,le_min_iff]
  omega

set_option maxHeartbeats 1500000 in
theorem coupled_strips_centre (a z : Nat) (h₀ h₁ h₂ h₃ A B p₀ p₁ q₀ q₁ : Int)
    (hA : 0≤A) (hB : 0≤B) (hp : p₁%2=p₀%2) (hq : q₀%2=p₀%2) (hr : q₁%2=p₀%2) :
    gridMass (bandWindow A 0) (bandWindow B 0) (fun x y=>coupledStrips a h₀ h₁ h₂ h₃ x y p₀ p₁ q₀ q₁ z) ≤
      gridMass (bandWindow A 0) (bandWindow B 0) (fun x y=>coupledStrips a h₀ h₁ h₂ h₃ x y 0 0 0 0 z) := by
  let g := thresholdRadii a z h₀ h₁ h₂ h₃
  by_cases hw : widthsAt a z h₀ h₁ h₂ h₃
  · obtain ⟨i,hi⟩ : ∃ i, g.axial A false i=g.xCap A := pick_three _
    obtain ⟨j,hj⟩ : ∃ j, g.axial B true j=g.yCap B := pick_three _
    obtain ⟨k,hk⟩ : ∃ k, g.diagonal false k=g.diagonalCap false := pick_three _
    obtain ⟨l,hl⟩ : ∃ l, g.diagonal true l=g.diagonalCap true := pick_three _
    let cx := CoupledRadii.axialCentre p₀ p₁ q₀ q₁ false i
    let cy := CoupledRadii.axialCentre p₀ p₁ q₀ q₁ true j
    let u := CoupledRadii.diagonalCentre p₀ p₁ q₀ q₁ false k
    let w := CoupledRadii.diagonalCentre p₀ p₁ q₀ q₁ true l
    refine le_trans (grid_mass_mono _ _ (bandWindow (g.xCap A) cx) (bandWindow (g.yCap B) cy)
      _ (diagonalBands (g.diagonalCap false) (g.diagonalCap true) u w)
      (layer_window_nodup _ _) (layer_window_nodup _ _) ?_) ?_
    · intro x hx y hy hs
      have H := strips_to_bands a z h₀ h₁ h₂ h₃ A B x y p₀ p₁ q₀ q₁
        (by simpa using (mem_band_window _ _ _).mp hx) (by simpa using (mem_band_window _ _ _).mp hy) hs
      obtain ⟨hxi,hyj,huk,hwl⟩ := H
      refine ⟨(mem_band_window _ _ _).mpr ?_,(mem_band_window _ _ _).mpr ?_,?_,?_⟩
      · rw [←hi]; exact hxi i
      · rw [←hj]; exact hyj j
      · change |x+y-u|≤g.diagonalCap false
        rw [←hk]; exact huk k
      · change |x-y-w|≤g.diagonalCap true
        rw [←hl]; exact hwl l
    · obtain ⟨hx,hy,hc,he⟩ := threshold_radii_nonnegative a z h₀ h₁ h₂ h₃ A B hA hB hw
      have hcap := coupled_radius_compensation g A B p₀ p₁ q₀ q₁ k l
        (coupled_offsets_nonnegative a z hw.1) hq.symm hr.symm (hp.trans hq.symm) (hp.trans hr.symm)
      rw [hk,hl] at hcap
      refine le_trans (shifted_octagon_centre _ _ _ _ cx cy u w hx hy hc he hcap) ?_
      apply grid_mass_mono _ _ _ _ _ _ (layer_window_nodup _ _) (layer_window_nodup _ _)
      intro x hx y hy hs
      have hx' : |x|≤g.xCap A := by simpa using (mem_band_window _ _ _).mp hx
      have hy' : |y|≤g.yCap B := by simpa using (mem_band_window _ _ _).mp hy
      have hxA : g.xCap A≤A := min_le_left _ _
      have hyB : g.yCap B≤B := min_le_left _ _
      refine ⟨(mem_band_window _ _ _).mpr (by simpa using hx'.trans hxA),
        (mem_band_window _ _ _).mpr (by simpa using hy'.trans hyB),?_⟩
      apply centre_bands_to_strips a z h₀ h₁ h₂ h₃ A B x y hw hx' hy'
      · simpa [diagonalBands] using hs.1
      · simpa [diagonalBands] using hs.2
  · apply grid_mass_mono _ _ _ _ _ _ (layer_window_nodup _ _) (layer_window_nodup _ _)
    intro x hx y hy hs
    exact False.elim (hw ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2.1⟩)

#print axioms coupled_strips_centre

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

theorem coupled_length_centre (a : Nat) (h₀ h₁ h₂ h₃ A B p₀ p₁ q₀ q₁ : Int)
    (hA : 0≤A) (hB : 0≤B) (hp : p₁%2=p₀%2) (hq : q₀%2=p₀%2) (hr : q₁%2=p₀%2) :
    sumN (bandWindow A 0) (fun x=>sumN (bandWindow B 0)
      (fun y=>coupledLength a h₀ h₁ h₂ h₃ x y p₀ p₁ q₀ q₁)) ≤
      sumN (bandWindow A 0) (fun x=>sumN (bandWindow B 0)
        (fun y=>coupledLength a h₀ h₁ h₂ h₃ x y 0 0 0 0)) := by
  let xs := bandWindow A 0
  let ys := bandWindow B 0
  let N := 4*a+2
  let F := fun p₀ p₁ q₀ q₁ x y=>coupledLength a h₀ h₁ h₂ h₃ x y p₀ p₁ q₀ q₁
  have hrange (p₀ p₁ q₀ q₁ x y : Int) : F p₀ p₁ q₀ q₁ x y≤N := by
    by_contra! h
    have h' : (N+1)≤coupledLength a h₀ h₁ h₂ h₃ x y p₀ p₁ q₀ q₁ := by exact h
    have h'' := (five_window_level _ _ (N+1) (by omega)).mp h' 0 0
    simp [coupledCenters,coupledWindowRadii,N] at h''
    omega
  have he (p₀ p₁ q₀ q₁ : Int) (hp : p₁%2=p₀%2) (hq : q₀%2=p₀%2) (hr : q₁%2=p₀%2) :
      sumN xs (fun x=>sumN ys (fun y=>F p₀ p₁ q₀ q₁ x y)) =
        sumN (List.range N) (fun j=>gridMass xs ys
          (fun x y=>coupledStrips a h₀ h₁ h₂ h₃ x y p₀ p₁ q₀ q₁ (j+1))) := by
    let l := fun x y j=> if j<F p₀ p₁ q₀ q₁ x y then 1 else 0
    have hxy (x y : Int) : F p₀ p₁ q₀ q₁ x y=sumN (List.range N) (l x y) :=
      (level_sum_range N _ (hrange _ _ _ _ _ _)).symm
    simp_rw [hxy,layer_sum_swap ys (List.range N), layer_sum_swap xs (List.range N)]
    apply congrArg (sumN _)
    funext j
    unfold gridMass
    apply congrArg (sumN _)
    funext x
    apply congrArg (sumN _)
    funext y
    have h' : j<F p₀ p₁ q₀ q₁ x y ↔
        coupledStrips a h₀ h₁ h₂ h₃ x y p₀ p₁ q₀ q₁ (j+1) :=
      (show j<F p₀ p₁ q₀ q₁ x y ↔ j+1≤F p₀ p₁ q₀ q₁ x y by omega).trans
        (coupled_length_level a h₀ h₁ h₂ h₃ x y p₀ p₁ q₀ q₁ (j+1) (by omega) hp hq hr)
    by_cases h : j<F p₀ p₁ q₀ q₁ x y
    · exact (if_pos h).trans (if_pos (h'.mp h)).symm
    · exact (if_neg h).trans (if_neg (fun hi=>h (h'.mpr hi))).symm
  change sumN xs (fun x=>sumN ys (fun y=>F p₀ p₁ q₀ q₁ x y)) ≤
    sumN xs (fun x=>sumN ys (fun y=>F 0 0 0 0 x y))
  rw [he _ _ _ _ hp hq hr,he 0 0 0 0 rfl rfl rfl]
  apply sumN_mono
  intro j hj
  exact coupled_strips_centre a (j+1) h₀ h₁ h₂ h₃ A B p₀ p₁ q₀ q₁ hA hB hp hq hr

private def compCentre₀ (x y p : Int) : Int := x+y-p
private def compCentre₁ (x y p : Int) : Int := p-x-y
private def compCentre₂ (x y q : Int) : Int := x-y-q
private def compCentre₃ (x y q : Int) : Int := q-x+y

private def coupledRowOK (h₀ h₁ h₂ h₃ t x y p₀ p₁ q₀ q₁ : Int) : Prop :=
  t%2=(compCentre₀ x y p₀-1)%2 ∧
  |t-compCentre₀ x y p₀|≤2*h₀-1 ∧ |t-compCentre₁ x y p₁|≤2*h₁-1 ∧
  |t-compCentre₂ x y q₀|≤2*h₂-1 ∧ |t-compCentre₃ x y q₁|≤2*h₃-1

private instance (h₀ h₁ h₂ h₃ t x y p₀ p₁ q₀ q₁ : Int) :
    Decidable (coupledRowOK h₀ h₁ h₂ h₃ t x y p₀ p₁ q₀ q₁) := by
  unfold coupledRowOK
  infer_instance

set_option maxHeartbeats 1500000 in
theorem coupled_pascal_row (a : Nat) (h₀ h₁ h₂ h₃ x y p₀ p₁ q₀ q₁ : Int)
    (hp : p₁%2=p₀%2) (hq : q₀%2=p₀%2) (hr : q₁%2=p₀%2)
    (n : Nat) (hn : a+1≤n) :
    sumN (bandWindow n 0) (fun t=>
      if coupledRowOK h₀ h₁ h₂ h₃ t x y p₀ p₁ q₀ q₁ then smoothBandWeight a t else 0) =
      coupledLength a h₀ h₁ h₂ h₃ x y p₀ p₁ q₀ q₁ := by
  let c₀ := compCentre₀ x y p₀
  let c₁ := compCentre₁ x y p₁
  let c₂ := compCentre₂ x y q₀
  let c₃ := compCentre₃ x y q₁
  let lo := max (c₀-(2*h₀-1)) (max (c₁-(2*h₁-1)) (max (c₂-(2*h₂-1)) (c₃-(2*h₃-1))))
  let hi := min (c₀+(2*h₀-1)) (min (c₁+(2*h₁-1)) (min (c₂+(2*h₂-1)) (c₃+(2*h₃-1))))
  have hlo : lo%2=(c₀-1)%2 := by
    dsimp [lo,c₀,c₁,c₂,c₃,compCentre₀,compCentre₁,compCentre₂,compCentre₃]
    omega
  have hhi : hi%2=(c₀-1)%2 := by
    dsimp [hi,c₀,c₁,c₂,c₃,compCentre₀,compCentre₁,compCentre₂,compCentre₃]
    omega
  have hgood (t : Int) : t∈binomialStride lo hi ↔ coupledRowOK h₀ h₁ h₂ h₃ t x y p₀ p₁ q₀ q₁ := by
    rw [binomial_stride_mem,hlo]
    change _ ↔ t%2=(c₀-1)%2 ∧ |t-c₀|≤2*h₀-1 ∧ |t-c₁|≤2*h₁-1 ∧
      |t-c₂|≤2*h₂-1 ∧ |t-c₃|≤2*h₃-1
    simp only [lo,hi,max_le_iff,le_min_iff,abs_le]
    omega
  have hs : coupledLength a h₀ h₁ h₂ h₃ x y p₀ p₁ q₀ q₁=
      sumN (binomialStride lo hi) (smoothBandWeight a) := by
    unfold coupledLength binomialStride
    rw [sumN_map]
    symm
    apply five_window_pascal a _ _ (by simp [coupledCenters]) (by simp [coupledWindowRadii])
      lo hi (hlo.trans hhi.symm)
    · dsimp [fourClampLo,coupledCenters,coupledWindowRadii,lo,c₀,c₁,c₂,c₃,
        compCentre₀,compCentre₁,compCentre₂,compCentre₃]
      omega
    · dsimp [fourClampHi,coupledCenters,coupledWindowRadii,hi,c₀,c₁,c₂,c₃,
        compCentre₀,compCentre₁,compCentre₂,compCentre₃]
      omega
  rw [hs]
  apply Nat.le_antisymm
  · apply layer_sum_subset _ _ _ _ (layer_window_nodup _ _)
    intro t ht hv
    by_cases h : coupledRowOK h₀ h₁ h₂ h₃ t x y p₀ p₁ q₀ q₁
    · exact ⟨(hgood t).mpr h,Nat.le_of_eq (if_pos h)⟩
    · exact False.elim (hv (if_neg h))
  · apply layer_sum_subset _ _ _ _ (binomial_stride_nodup _ _)
    intro t ht hv
    have he : |t|≤(n:Int) := by
      by_contra h
      apply hv
      have h₀ : ¬|t-1|≤(a:Int) := by rw [abs_le] at *; omega
      have h₁ : ¬|t|≤(a:Int) := by omega
      have h₂ : ¬|t+1|≤(a:Int) := by rw [abs_le] at *; omega
      simp [smoothBandWeight,h₀,h₁,h₂]
    exact ⟨(mem_band_window _ _ _).mpr (by simpa using he),Nat.le_of_eq (if_pos ((hgood t).mp ht)).symm⟩

#print axioms coupled_length_centre
#print axioms coupled_pascal_row

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

private theorem even_window_split (n : Nat) (f : Int→Nat) :
    sumN (bandWindow n 0) (fun t=>evenRowWeight n t*f t) =
      sumN (List.range (n+1)) (fun b=>evenBandDrop n b*sumN (bandWindow b 0) f) := by
  simp_rw [even_row_band_layers n,←layer_sum_mul_right,layer_sum_swap (bandWindow n 0)]
  apply Nat.le_antisymm <;> apply sumN_mono <;> intro b hb
  all_goals
    have hbn : b≤n := by have := List.mem_range.mp hb; omega
    have hf (t : Int) :
        (if |t|≤(b:Int) then evenBandDrop n b else 0)*f t=
          evenBandDrop n b*(if |t|≤(b:Int) then f t else 0) := by
      by_cases h : |t|≤(b:Int) <;> simp [h]
    have E (v : Nat) : bandWindow v 0=integerWindow (-(v:Int)) (2*v+1) := by
      unfold bandWindow
      congr 1 <;> omega
    simp_rw [hf,layer_sum_mul_left,E,layer_window_cut n b hbn]
    exact le_rfl

private theorem pascal_window_split (m : Nat) (f : Int→Nat) :
    sumN (bandWindow (m+1:Nat) 0) (fun t=>evenRowWeight (m+1) t*f t) =
      sumN (List.range (m+1)) (fun a=>evenBandDrop m a*
        sumN (bandWindow (m+1:Nat) 0) (fun t=>smoothBandWeight a t*f t)) := by
  simp_rw [even_row_pascal_layers,←layer_sum_mul_right,layer_sum_swap (bandWindow (m+1:Nat) 0),Nat.mul_assoc,
    layer_sum_mul_left]

/-- Three binomial compensators with the canonical orientations of CF007. -/
def threeCompWeighted (m n l : Nat) (h₀ h₁ h₂ h₃ p₀ p₁ q₀ q₁ : Int) : Nat :=
  sumN (bandWindow n 0) (fun x=>evenRowWeight n x*
    sumN (bandWindow l 0) (fun y=>evenRowWeight l y*
      sumN (bandWindow m 0) (fun t=>if coupledRowOK h₀ h₁ h₂ h₃ t x y p₀ p₁ q₀ q₁ then evenRowWeight m t else 0)))

set_option maxHeartbeats 1500000 in
private theorem three_weighted_expansion (m n l : Nat) (h₀ h₁ h₂ h₃ p₀ p₁ q₀ q₁ : Int)
    (hp : p₁%2=p₀%2) (hq : q₀%2=p₀%2) (hr : q₁%2=p₀%2) :
    threeCompWeighted (m+1) n l h₀ h₁ h₂ h₃ p₀ p₁ q₀ q₁ =
      sumN (List.range (n+1)) (fun A=>evenBandDrop n A*
        sumN (List.range (l+1)) (fun B=>evenBandDrop l B*
          sumN (List.range (m+1)) (fun a=>evenBandDrop m a*
            sumN (bandWindow A 0) (fun x=>sumN (bandWindow B 0)
              (fun y=>coupledLength a h₀ h₁ h₂ h₃ x y p₀ p₁ q₀ q₁))))) := by
  let F := fun (x y : Int) (a : Nat)=>coupledLength a h₀ h₁ h₂ h₃ x y p₀ p₁ q₀ q₁
  have hrow (x y : Int) :
      sumN (bandWindow (m+1:Nat) 0) (fun t=>
        if coupledRowOK h₀ h₁ h₂ h₃ t x y p₀ p₁ q₀ q₁ then evenRowWeight (m+1) t else 0) =
        sumN (List.range (m+1)) (fun a=>evenBandDrop m a*F x y a) := by
    let f := fun t=>if coupledRowOK h₀ h₁ h₂ h₃ t x y p₀ p₁ q₀ q₁ then 1 else 0
    have hweight (t : Int) : evenRowWeight (m+1) t*f t =
        (if coupledRowOK h₀ h₁ h₂ h₃ t x y p₀ p₁ q₀ q₁ then evenRowWeight (m+1) t else 0) := by
      by_cases h : coupledRowOK h₀ h₁ h₂ h₃ t x y p₀ p₁ q₀ q₁ <;> simp [f,h]
    simp_rw [←hweight]
    rw [pascal_window_split]
    apply Nat.le_antisymm <;> apply sumN_mono <;> intro a ha
    all_goals
      have hma : a+1≤m+1 := by have := List.mem_range.mp ha; omega
      have hsmooth (t : Int) : smoothBandWeight a t*f t =
          (if coupledRowOK h₀ h₁ h₂ h₃ t x y p₀ p₁ q₀ q₁ then smoothBandWeight a t else 0) := by
        by_cases h : coupledRowOK h₀ h₁ h₂ h₃ t x y p₀ p₁ q₀ q₁ <;> simp [f,h]
      simp_rw [hsmooth,coupled_pascal_row a h₀ h₁ h₂ h₃ x y p₀ p₁ q₀ q₁ hp hq hr (m+1) hma]
      exact le_rfl
  unfold threeCompWeighted
  simp_rw [hrow,even_window_split n,even_window_split l]
  apply congrArg (sumN _)
  funext A
  congr 1
  simp_rw [layer_sum_swap (bandWindow A 0) (List.range (l+1)),layer_sum_mul_left]
  apply congrArg (sumN _)
  funext B
  congr 1
  simp_rw [layer_sum_swap (bandWindow B 0) (List.range (m+1)),layer_sum_mul_left,
    layer_sum_swap (bandWindow A 0) (List.range (m+1)),layer_sum_mul_left]
  rfl

theorem three_comp_weighted_centre (m n l : Nat) (hm : 0<m) (h₀ h₁ h₂ h₃ p₀ p₁ q₀ q₁ : Int)
    (hp : p₁%2=p₀%2) (hq : q₀%2=p₀%2) (hr : q₁%2=p₀%2) :
    threeCompWeighted m n l h₀ h₁ h₂ h₃ p₀ p₁ q₀ q₁≤
      threeCompWeighted m n l h₀ h₁ h₂ h₃ 0 0 0 0 := by
  cases m with
  | zero => omega
  | succ m =>
    rw [three_weighted_expansion _ _ _ _ _ _ _ _ _ _ _ hp hq hr,
      three_weighted_expansion _ _ _ _ _ _ _ 0 0 0 0 rfl rfl rfl]
    apply sumN_mono
    intro A _
    apply Nat.mul_le_mul_left
    apply sumN_mono
    intro B _
    apply Nat.mul_le_mul_left
    apply sumN_mono
    intro a _
    exact Nat.mul_le_mul_left _ (coupled_length_centre _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) hp hq hr)

#print axioms three_comp_weighted_centre

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

private def threeLinear (m n l : Nat) (f : Int→Int→Int→Nat) : Nat :=
  sumN (bandWindow n 0) (fun x=>evenRowWeight n x*
    sumN (bandWindow l 0) (fun y=>evenRowWeight l y*
      sumN (bandWindow m 0) (fun t=>evenRowWeight m t*f t x y)))

private def threeDeviation (j k l : Fin 4) (δ : Fin 4→Int) (t x y : Int) (i : Fin 4) : Int :=
  tetraCompSign j i*t+tetraCompSign k i*x+tetraCompSign l i*y-δ i

private theorem three_deviation_parity (j k l : Fin 4) (δ : Fin 4→Int) (t x y : Int) (i : Fin 4) :
    threeDeviation j k l δ t x y i%2=(t+x+y-δ i)%2 := by
  unfold threeDeviation tetraCompSign
  split <;> split <;> split <;> omega

private def threeUniform (m n l : Nat) (j k v : Fin 4) (p : Int)
    (δ : Fin 4→Int) (r : Fin 4→Nat) : Nat :=
  threeLinear m n l (fun t x y=>if (t+x+y)%2=p ∧ layerInside4 (threeDeviation j k v δ t x y) r
    then 1 else 0)

private theorem three_impulse_convolution {α : Type} (ls : List α) (w : α→Nat)
    (q : Fin 4→Nat) (f : α→(Fin 4→Nat)→Nat) :
    sumN ls (fun x=>w x*quadLayer q (fun r=>quadDrop q r*f x r)) =
      quadLayer q (fun r=>quadDrop q r*sumN ls (fun x=>w x*f x r)) := by
  have h : (fun x=>w x*quadLayer q (fun r=>quadDrop q r*f x r)) =
      fun x=>quadLayer q (fun r=>quadDrop q r*(w x*f x r)) := by
    funext x
    rw [←quad_layer_scale]
    apply congrArg (quadLayer q)
    funext r
    ac_rfl
  rw [h,quad_layer_exchange]
  simp_rw [layer_sum_mul_left]

private theorem three_product_layers (m n l : Nat) (j k v : Fin 4) (p : Int)
    (δ : Fin 4→Int) (q : Fin 4→Nat) (hp01 : p=0 ∨ p=1) (hp : ∀ i,(p-δ i)%2=1) :
    threeLinear m n l (fun t x y=>product4 (fun i=>signedRowWeight (2*q i+1) (threeDeviation j k v δ t x y i))) =
      quadLayer q (fun r=>quadDrop q r*threeUniform m n l j k v p δ r) := by
  have h (t x y : Int) :
      product4 (fun i=>signedRowWeight (2*q i+1) (threeDeviation j k v δ t x y i)) =
        quadLayer q (fun r=>quadDrop q r*
          (if (t+x+y)%2=p ∧ layerInside4 (threeDeviation j k v δ t x y) r then 1 else 0)) := by
    by_cases h : (t+x+y)%2=p
    · have hpar (i : Fin 4) : threeDeviation j k v δ t x y i%2=1 := by
        rw [three_deviation_parity]
        have := hp i
        omega
      rw [product_odd_four_layers _ _ hpar]
      apply congrArg (quadLayer q)
      funext r
      by_cases hh : layerInside4 (threeDeviation j k v δ t x y) r <;> simp [h,hh]
    · have h₀ : threeDeviation j k v δ t x y 0%2≠1 := by
        rw [three_deviation_parity]
        have := hp 0
        rcases hp01 with hh|hh <;> omega
      simp [product4,signed_row_wrong_phase _ _ h₀,h,quadLayer,layer_sum_const]
  unfold threeLinear
  simp_rw [h,three_impulse_convolution]
  rfl

private theorem three_uniform_row (j k l u : Fin 4) (hjk : j≠k) (hjl : j≠l) (hkl : k≠l)
    (hu : u≠j ∧ u≠k ∧ u≠l) (hcover : ∀ i : Fin 4, i=j ∨ i=k ∨ i=l ∨ i=u)
    (p : Int) (δ : Fin 4→Int) (r : Fin 4→Nat) (hp : p=0 ∨ p=1) (hc : ∀ i, (p-δ i)%2=1) (t x y : Int) :
    ((t+x+y)%2=p ∧ layerInside4 (threeDeviation j k l δ t x y) r) ↔
      coupledRowOK ((r j:Int)+1) ((r u:Int)+1) ((r k:Int)+1) ((r l:Int)+1)
        t x y (δ j) (δ u) (-δ k) (δ l) := by
  have hphase : (t+x+y)%2=p ↔ t%2=(compCentre₀ x y (δ j)-1)%2 := by
    unfold compCentre₀
    have := hc j
    rcases hp with hh|hh <;> omega
  have h₁ : threeDeviation j k l δ t x y j= -(t-compCentre₀ x y (δ j)) := by
    simp [threeDeviation,tetraCompSign,Ne.symm hjk,Ne.symm hjl,compCentre₀]
    omega
  have h₂ : threeDeviation j k l δ t x y u= t-compCentre₁ x y (δ u) := by
    simp [threeDeviation,tetraCompSign,Ne.symm hu.1,Ne.symm hu.2.1,Ne.symm hu.2.2,compCentre₁]
    omega
  have h₃ : threeDeviation j k l δ t x y k= t-compCentre₂ x y (-δ k) := by
    simp [threeDeviation,tetraCompSign,hjk,Ne.symm hkl,compCentre₂]
    omega
  have h₄ : threeDeviation j k l δ t x y l= t-compCentre₃ x y (δ l) := by
    simp [threeDeviation,tetraCompSign,hjl,hkl,compCentre₃]
    omega
  unfold coupledRowOK
  rw [←hphase]
  apply and_congr_right'
  constructor
  · intro h
    have hh₁ := h j
    have hh₂ := h u
    have hh₃ := h k
    have hh₄ := h l
    rw [h₁,abs_neg] at hh₁
    rw [h₂] at hh₂
    rw [h₃] at hh₃
    rw [h₄] at hh₄
    exact ⟨by omega,by omega,by omega,by omega⟩
  · rintro ⟨hh₁,hh₂,hh₃,hh₄⟩ i
    rcases hcover i with rfl|rfl|rfl|rfl
    · rw [h₁,abs_neg]; omega
    · rw [h₃]; omega
    · rw [h₄]; omega
    · rw [h₂]; omega

private theorem three_uniform_weighted (m n l : Nat) (j k v u : Fin 4) (hjk : j≠k) (hjv : j≠v)
    (hkv : k≠v) (hu : u≠j ∧ u≠k ∧ u≠v) (hcover : ∀ i : Fin 4, i=j ∨ i=k ∨ i=v ∨ i=u)
    (p : Int) (δ : Fin 4→Int) (r : Fin 4→Nat) (hp : p=0 ∨ p=1) (hc : ∀ i,(p-δ i)%2=1) :
    threeUniform m n l j k v p δ r =
      threeCompWeighted m n l ((r j:Int)+1) ((r u:Int)+1) ((r k:Int)+1) ((r v:Int)+1)
        (δ j) (δ u) (-δ k) (δ v) := by
  unfold threeUniform threeLinear threeCompWeighted
  apply congrArg (sumN _)
  funext x
  congr 1
  apply congrArg (sumN _)
  funext y
  congr 1
  apply congrArg (sumN _)
  funext t
  dsimp only
  have h := three_uniform_row j k v u hjk hjv hkv hu hcover p δ r hp hc t x y
  by_cases hh : (t+x+y)%2=p ∧ layerInside4 (threeDeviation j k v δ t x y) r
  · rw [if_pos hh,if_pos (h.mp hh),Nat.mul_one]
  · rw [if_neg hh,if_neg (fun hg=>hh (h.mpr hg)),Nat.mul_zero]

theorem three_uniform_centre (m n l : Nat) (hm : 0<m) (j k v : Fin 4)
    (hjk : j≠k) (hjv : j≠v) (hkv : k≠v) (δ : Fin 4→Int) (r : Fin 4→Nat)
    (hd : ∀ i, δ i%2=1) :
    threeUniform m n l j k v 0 δ r≤threeUniform m n l j k v 1 0 r := by
  have geom : ∀ j k v : Fin 4, j≠k → j≠v → k≠v →
      ∃ u : Fin 4, (u≠j ∧ u≠k ∧ u≠v) ∧ (∀ i : Fin 4, i=j ∨ i=k ∨ i=v ∨ i=u) := by decide
  obtain ⟨u,hu,hcover⟩ := geom j k v hjk hjv hkv
  rw [three_uniform_weighted m n l j k v u hjk hjv hkv hu hcover 0 δ r (Or.inl rfl) (fun i=>by have := hd i; omega),
    three_uniform_weighted m n l j k v u hjk hjv hkv hu hcover 1 0 r (Or.inr rfl) (by intro i; rfl)]
  simp only [Pi.zero_apply,neg_zero]
  exact three_comp_weighted_centre _ _ _ hm _ _ _ _ _ _ _ _
    (by rw [hd,hd]) (by have := hd k; have := hd j; omega) (by rw [hd,hd])

#print axioms three_uniform_centre

private theorem three_fibre_to_rows (a b c d : Cube) (w : Fin 256) (hw : tetraWords.contains w.val)
    (j k l : Fin 4) (m n v : Nat) (q : Fin 4→Nat)
    (ha : ∀ i, multiplicities a (tetraProfile w.val i)=((2*q i+1:Nat):Int))
    (hao : ∀ u : Fin 8, bit w.val u.val=0 → multiplicities a u=0)
    (hb : multiplicities b (singletonOpposite w.val j)=2*(m:Int))
    (hbo : ∀ u≠singletonOpposite w.val j, multiplicities b u=0)
    (hc : multiplicities c (singletonOpposite w.val k)=2*(n:Int))
    (hco : ∀ u≠singletonOpposite w.val k, multiplicities c u=0)
    (hd : multiplicities d (singletonOpposite w.val l)=2*(v:Int))
    (hdo : ∀ u≠singletonOpposite w.val l, multiplicities d u=0)
    (s : Score) (hs : ∀ i, tetraTwiceCoord w.val s i%2=0) :
    fibre (c++(d++(b++a))) s =
      threeLinear m n v (fun t x y=>product4 (fun i=>signedRowWeight (2*q i+1)
        (threeDeviation j k l (fun i=>tetraTwiceCoord w.val s i/2) t x y i))) := by
  let T (v : Fin 4) (t : Int) := moment (compDeviation (singletonOpposite w.val v) t)
  let V (t x y : Int) := s-T k x-T l y-T j t
  have hcoord (i : Fin 4) (t x y : Int) :
      tetraTwiceCoord w.val (V t x y) i =
        tetraTwiceCoord w.val s i-2*x*tetraCompSign k i-2*y*tetraCompSign l i-2*t*tetraCompSign j i := by
    dsimp [V,T]
    rw [tetra_twice_coord_sub,tetra_twice_coord_sub,tetra_twice_coord_sub,
      comp_moment_coords w hw,comp_moment_coords w hw,comp_moment_coords w hw]
    rfl
  have hrow (t x y : Int) : fibre a (V t x y) =
      product4 (fun i=>signedRowWeight (2*q i+1)
        (threeDeviation j k l (fun i=>tetraTwiceCoord w.val s i/2) t x y i)) := by
    have hpar (i : Fin 4) : tetraTwiceCoord w.val (V t x y) i%2=0 := by
      rw [hcoord]
      have h := hs i
      unfold tetraCompSign
      split <;> split <;> split <;> omega
    rw [signed_tetra_row_product a w hw _ ha hao _ hpar]
    congr 1
    funext i
    rw [hcoord]
    have he : (tetraTwiceCoord w.val s i-2*x*tetraCompSign k i-2*y*tetraCompSign l i-2*t*tetraCompSign j i)/2=
        -threeDeviation j k l (fun i=>tetraTwiceCoord w.val s i/2) t x y i := by
      have h := hs i
      unfold threeDeviation tetraCompSign
      dsimp only
      split <;> split <;> split <;> omega
    rw [he,signed_row_symmetric]
  have hwin (r : Nat) : bandWindow r 0=integerWindow (-(r:Int)) (2*r+1) := by
    unfold bandWindow
    congr 1 <;> omega
  unfold threeLinear
  simp only [hwin]
  rw [single_compensator_convolution (d++(b++a)) c _ n hc hco]
  apply congrArg (sumN _)
  funext x
  change evenRowWeight n x*fibre (d++(b++a)) (s-T k x)=_
  rw [single_compensator_convolution (b++a) d _ v hd hdo]
  congr 1
  apply congrArg (sumN _)
  funext y
  change evenRowWeight v y*fibre (b++a) (s-T k x-T l y)=_
  rw [single_compensator_convolution a b _ m hb hbo]
  congr 1
  apply congrArg (sumN _)
  funext t
  change evenRowWeight m t*fibre a (V t x y)=_
  rw [hrow]

/-- F-d with three compensators and unrestricted odd tetrahedral sizes. -/
theorem three_compensator_fibre (a b c d : Cube) (w : Fin 256) (hw : tetraWords.contains w.val)
    (j k l : Fin 4) (hjk : j≠k) (hjl : j≠l) (hkl : k≠l) (m n v : Nat) (hm : 0<m)
    (q : Fin 4→Nat)
    (ha : ∀ i, multiplicities a (tetraProfile w.val i)=((2*q i+1:Nat):Int))
    (hao : ∀ u : Fin 8, bit w.val u.val=0 → multiplicities a u=0)
    (hb : multiplicities b (singletonOpposite w.val j)=2*(m:Int))
    (hbo : ∀ u≠singletonOpposite w.val j, multiplicities b u=0)
    (hc : multiplicities c (singletonOpposite w.val k)=2*(n:Int))
    (hco : ∀ u≠singletonOpposite w.val k, multiplicities c u=0)
    (hd : multiplicities d (singletonOpposite w.val l)=2*(v:Int))
    (hdo : ∀ u≠singletonOpposite w.val l, multiplicities d u=0)
    (x y z : Int) (hodd : (x+y+z)%2=1) :
    fibre (c++(d++(b++a))) (doubledTarget x y z)≤fibre (c++(d++(b++a))) 0 := by
  let δ := fun i=>tetraTwiceCoord w.val (doubledTarget x y z) i/2
  have hδ (i : Fin 4) : δ i%2=1 := by
    have hh := tetra_odd_target_phase w hw x y z hodd i
    dsimp [δ]
    omega
  have hdst (i : Fin 4) : tetraTwiceCoord w.val (doubledTarget x y z) i%2=0 := by
    have hh := tetra_odd_target_phase w hw x y z hodd i
    omega
  let conv := three_fibre_to_rows a b c d w hw j k l m n v q ha hao hb hbo hc hco hd hdo
  rw [conv _ hdst,conv 0 (by intro i; rw [tetra_twice_coord_zero]; rfl)]
  have hh : (fun i=>tetraTwiceCoord w.val 0 i/2)=0 := by funext i; simp [tetra_twice_coord_zero]
  rw [hh,three_product_layers m n v j k l 0 δ q (Or.inl rfl) (by intro i; have := hδ i; omega),
    three_product_layers m n v j k l 1 0 q (Or.inr rfl) (by intro i; rfl)]
  apply quad_layer_mono
  intro r
  exact Nat.mul_le_mul_left _ (three_uniform_centre m n v hm j k l hjk hjl hkl δ r hδ)

#print axioms three_compensator_fibre

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

private def fdSevenPairs : List (Nat×Nat) := auditedCF3Pairs.filter fun (s,w)=>
  decide (supportCount s=7) && tetraWords.contains w

private def sevenShape (s w : Nat) (j k l : Fin 4) : Prop :=
  j≠k ∧ j≠l ∧ k≠l ∧ ∀ p : Fin 8,
    bit s p.val=(if p=singletonOpposite w j ∨ p=singletonOpposite w k ∨ p=singletonOpposite w l
      then 1 else bit w p.val)

private instance (s w : Nat) (j k l : Fin 4) : Decidable (sevenShape s w j k l) := by
  unfold sevenShape
  infer_instance

private def fdSevenWitnesses : List ((Nat×Nat)×Fin 4×Fin 4×Fin 4) :=
  [((127,105),1,2,3),((239,105),0,2,3),((251,105),0,1,3),((253,105),0,1,2),
   ((191,150),1,2,3),((223,150),0,2,3),((247,150),0,1,3),((254,150),0,1,2)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fd_seven_support_certificate :
    fdSevenPairs.length=8 ∧ fdSevenPairs=fdSevenWitnesses.map Prod.fst ∧
      fdSevenWitnesses.all (fun ((s,w),j,k,l)=>decide (sevenShape s w j k l))=true := by
  decide

set_option maxHeartbeats 4000000 in
theorem cf3_fd_seven_support (xs : Cube) (x y z : Int)
    (hs : supportCount (cfSupportMask (multiplicities xs))=7)
    (hw : tetraWords.contains (parityBits (multiplicities xs)))
    (ho : (x+y+z)%2=1) (hc : 0<fibre xs 0) :
    fibre xs (doubledTarget x y z)≤fibre xs 0 := by
  let s := cfSupportMask (multiplicities xs)
  let w : Fin 256 := ⟨parityBits (multiplicities xs),parityBits_lt _⟩
  have he : xs≠[] := by
    intro hh
    subst xs
    change tetraWords.contains 0=true at hw
    contradiction
  have hp : (s,w.val)∈auditedCF3Pairs := (cf_real_input_audit xs he hc).1
  have hmem : (s,w.val)∈fdSevenPairs := by
    unfold fdSevenPairs
    refine List.mem_filter.mpr ⟨hp,?_⟩
    change (decide (supportCount s=7) && tetraWords.contains w.val)=true
    have hh : supportCount s=7 := hs
    have hw' : tetraWords.contains w.val=true := hw
    rw [hw',decide_eq_true hh]
    rfl
  rw [fd_seven_support_certificate.2.1] at hmem
  have hshape : ∃ j k l : Fin 4, sevenShape s w.val j k l := by
    obtain ⟨entry,hentry,heq⟩ := List.mem_map.mp hmem
    rcases entry with ⟨⟨s',w'⟩,j,k,l⟩
    change (s',w')=(s,w.val) at heq
    have h := List.all_eq_true.mp fd_seven_support_certificate.2.2 _ hentry
    change decide (sevenShape s' w' j k l)=true at h
    have hs' := congrArg Prod.fst heq
    have hw' := congrArg Prod.snd heq
    dsimp only at hs' hw'
    exact ⟨j,k,l,hs' ▸ hw' ▸ of_decide_eq_true h⟩
  obtain ⟨j,k,l,hjk,hjl,hkl,hmask⟩ := hshape
  let u := singletonOpposite w.val j
  let v := singletonOpposite w.val k
  let t := singletonOpposite w.val l
  have huv : u≠v := opposite_profile_injective w hw j k hjk
  have hut : u≠t := opposite_profile_injective w hw j l hjl
  have hvt : v≠t := opposite_profile_injective w hw k l hkl
  have hu : bit w.val u.val=0 := k2_opp_bit w hw j
  have hv : bit w.val v.val=0 := k2_opp_bit w hw k
  have ht : bit w.val t.val=0 := k2_opp_bit w hw l
  let a := xs.filter (fun p=>decide (bit w.val p.val=1))
  let row := fun q : Fin 8=>xs.filter (fun p=>decide (p=q))
  have hA (p : Fin 8) : multiplicities a p=if bit w.val p.val=1 then multiplicities xs p else 0 := by
    simpa [a] using filter_multiplicities xs (fun p=>decide (bit w.val p.val=1)) p
  have hR (p q : Fin 8) : multiplicities (row q) p=if p=q then multiplicities xs p else 0 := by
    simpa [row] using filter_multiplicities xs (fun p=>decide (p=q)) p
  have hperm : (row v++(row t++(row u++a))).Perm xs := by
    apply List.perm_iff_count.mpr
    intro p
    apply Int.ofNat_inj.mp
    rw [multiplicities_count,multiplicities_count,multiplicities_append,multiplicities_append,
      multiplicities_append,Pi.add_apply,Pi.add_apply,Pi.add_apply,hA,hR,hR,hR]
    by_cases hpu : p=u
    · subst p
      simp [hu,huv,hut]
    · by_cases hpv : p=v
      · subst p
        simp [hv,hpu,hvt]
      · by_cases hpt : p=t
        · subst p
          simp [ht,hpu,hpv]
        · by_cases h1 : bit w.val p.val=1
          · simp [hpu,hpv,hpt,h1]
          · have hb := bits_range w.val p.val
            have h0 : bit w.val p.val=0 := by omega
            have hc0 := hmask p
            change bit s p.val=(if p=u ∨ p=v ∨ p=t then 1 else bit w.val p.val) at hc0
            simp [hpu,hpv,hpt,h0] at hc0
            have hz := zero_multiplicity_of_mask_zero xs p hc0
            simp [hpu,hpv,hpt,h1,hz]
  have hpos (p : Fin 8) (hp : bit s p.val=1) : 0<multiplicities xs p := by
    have hh := cf_support_mask_at (multiplicities xs) p
    change (bit s p.val:Int)=_ at hh
    rw [hp] at hh
    split at hh <;> omega
  have hposu : 0<multiplicities xs u := by apply hpos; rw [hmask]; simp [u]
  let m := (multiplicities xs u/2).toNat
  let n := (multiplicities xs v/2).toNat
  let a₃ := (multiplicities xs t/2).toNat
  let q := fun i=>((multiplicities a (tetraProfile w.val i))/2).toNat
  have hpar (p : Fin 8) : multiplicities xs p%2=(bit w.val p.val:Int) := (parityBits_at _ p).symm
  have hrow (p : Fin 8) (h : bit w.val p.val=0) :
      multiplicities (row p) p=2*((multiplicities xs p/2).toNat:Int) := by
    rw [hR,if_pos rfl]
    have hh := hpar p
    rw [h] at hh
    have hn' := multiplicities_nonneg xs p
    omega
  have hm : 0<m := by
    have h := hpar u
    rw [hu] at h
    dsimp [m]
    omega
  have hAo (p : Fin 8) (hp : bit w.val p.val=0) : multiplicities a p=0 := by rw [hA,if_neg (by omega)]
  have hAq (i : Fin 4) : multiplicities a (tetraProfile w.val i)=((2*q i+1:Nat):Int) := by
    have hh := tetraProfile_inside w hw i
    have he := hpar (tetraProfile w.val i)
    rw [hh] at he
    have hn' := multiplicities_nonneg xs (tetraProfile w.val i)
    dsimp [q]
    rw [hA,if_pos hh]
    omega
  have hres := three_compensator_fibre a (row u) (row v) (row t) w hw j k l hjk hjl hkl m n a₃ hm q hAq hAo
    (hrow u hu) (fun p hp=>by rw [hR,if_neg hp])
    (hrow v hv) (fun p hp=>by rw [hR,if_neg hp])
    (hrow t ht) (fun p hp=>by rw [hR,if_neg hp]) x y z ho
  simpa only [fibre,signed_perm (hperm.map cubeScore)] using hres

/-- General half-cardinality comparison reduced to the four mixed orbit
representatives alone. -/
theorem cf3_half_cardinality_from_fe (fe : CF3FeRepresentatives)
    (xs : Cube) (t : Score) (ht : t 3=0) (hc : 0<fibre xs 0) :
    fibre xs t≤fibre xs 0 := by
  apply cf3_half_cardinality_from_residuals _ fe xs t ht hc
  intro x y z ns hlo hhi hw _ _ ho hn
  by_cases hs : supportCount (cfSupportMask (multiplicities ns))=6
  · exact cf3_fd_six_support ns x y z hs hw ho hn
  · exact cf3_fd_seven_support ns x y z (by omega) hw ho hn

#print axioms fd_seven_support_certificate
#print axioms cf3_fd_seven_support
#print axioms cf3_half_cardinality_from_fe

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

private def tetraFeWord (w : Nat) : List Nat :=
  [0,1,2,3].map fun i : Fin 4=>bit w (tetraProfile 105 i).val

private def oppositeFeWord (w : Nat) : List Nat :=
  [0,1,2,3].map fun i : Fin 4=>bit w (singletonOpposite 105 i).val

/-- On each F-e representative the words give the base support and parity
followed by the opposite support and parity. -/
theorem fe_representatives_in_tetra_coordinates :
    ([(111,15),(111,102),(127,15),(127,60)].map
      fun (s,w)=> (tetraFeWord s,tetraFeWord w,oppositeFeWord s,oppositeFeWord w)) =
    [([1,1,1,1],[1,1,0,0],[0,0,1,1],[0,0,1,1]),
     ([1,1,1,1],[0,0,1,1],[0,0,1,1],[0,0,1,1]),
     ([1,1,1,1],[1,1,0,0],[0,1,1,1],[0,0,1,1]),
     ([1,1,1,1],[0,1,1,0],[0,1,1,1],[0,1,1,0])] := by
  decide

#print axioms fe_representatives_in_tetra_coordinates

end
end CF028


open CoupledOctagon

namespace MixedOctagon

/-- e=0 selects x integral, e=1 selects x half integral. The axial interval
    has (2*b+1+e) points and the last strip is centred at w/2. -/
def gridCap (b r w e : Int) : Int :=
  min (2*b+1+e) (parityWidth r (w-e))

theorem grid_gain_bound (b r w e : Int) (hr : 0 ≤ r) :
    gridCap b r w e - gridCap b r 0 e ≤ 1 := by
  unfold gridCap
  rw [parity_width r (w-e) hr, parity_width r (0-e) hr]
  split <;> split <;> omega

theorem grid_first_level (b r w e : Int) (hr : 0 ≤ r)
    (_he : 0 ≤ e ∧ e ≤ 1)
    (hs : w%2=0 ∨ r%2=e ∨ 2*b+e≤r) :
    gridCap b r w e ≤ gridCap b r 0 e := by
  unfold gridCap
  rw [parity_width r (w-e) hr, parity_width r (0-e) hr]
  split <;> split <;> omega

theorem grid_preceding_loss (b bprev r w e : Int) (hr : 0 ≤ r)
    (he : 0 ≤ e ∧ e ≤ 1) (hb : b ≤ bprev)
    (hg : gridCap b r 0 e < gridCap b r w e) :
    gridCap bprev (r+1) w e + 1 ≤ gridCap bprev (r+1) 0 e := by
  have hh : 0 ≤ r+1 := by omega
  unfold gridCap at *
  rw [parity_width r (w-e) hr, parity_width r (0-e) hr] at hg
  rw [parity_width (r+1) (w-e) hh, parity_width (r+1) (0-e) hh]
  first | split at hg <;> (try split at hg) <;> (try split) <;> (try split) <;> omega

/-- Each gain later than index 0 is paid by its immediately preceding loss.
    The initial index may contribute the allowance. -/
theorem sum_with_allowance (f : Nat → Int) (allowance : Int) (ha : 0 ≤ allowance)
    (h0 : f 0 ≤ allowance) (h1 : ∀ i, f i ≤ 1)
    (hp : ∀ i, 0 < f (i+1) → f i ≤ -1) (n : Nat) :
    runningSum f n ≤ allowance := by
  have aux (n : Nat) : runningSum f (n+1) ≤ allowance ∧
      (f n ≤ -1 → runningSum f (n+1) ≤ allowance-1) := by
    induction n with
    | zero =>
      simp only [runningSum]
      omega
    | succ n ih =>
      rw [runningSum]
      have h := h1 (n+1)
      by_cases hg : 0 < f (n+1)
      · have hb := ih.2 (hp n hg)
        omega
      · have hb := ih.1
        omega
  cases n with
  | zero => simpa [runningSum] using ha
  | succ n => exact (aux n).1

theorem finite_grid_levels (b g : Nat → Int) (r w e allowance : Int) (N : Nat)
    (he : 0 ≤ e ∧ e ≤ 1) (ha : 0 ≤ allowance)
    (hR : ∀ i : Nat, i < N → 0 ≤ r-(i : Int))
    (hB : ∀ i : Nat, i+1 < N → b (i+1) ≤ b i)
    (hG : ∀ i : Nat, i < N → g i ≤ gridCap (b i) (r-(i : Int)) w e)
    (hFirst : gridCap (b 0) r w e ≤ gridCap (b 0) r 0 e + allowance) :
    runningSum g N ≤ runningSum (fun i => gridCap (b i) (r-(i : Int)) 0 e) N + allowance := by
  let base : Nat → Int := fun i => gridCap (b i) (r-(i : Int)) 0 e
  let f : Nat → Int := fun i => if i < N then g i - base i else 0
  have h0 : f 0 ≤ allowance := by
    by_cases hz : 0 < N
    · have h := hG 0 hz
      simp only [f, if_pos hz, base, Nat.cast_zero, sub_zero] at *
      omega
    · simp [f, hz, ha]
  have h1 (i : Nat) : f i ≤ 1 := by
    by_cases hi : i < N
    · have h := hG i hi
      have hc := grid_gain_bound (b i) (r-(i : Int)) w e (hR i hi)
      simp only [f, if_pos hi, base]
      omega
    · simp [f, hi]
  have hp (i : Nat) (hg : 0 < f (i+1)) : f i ≤ -1 := by
    by_cases hi : i+1 < N
    · have hj : i < N := by omega
      simp only [f, if_pos hi, base] at hg
      have h := hG (i+1) hi
      have hg' : gridCap (b (i+1)) (r-((i+1 : Nat) : Int)) 0 e <
          gridCap (b (i+1)) (r-((i+1 : Nat) : Int)) w e := by omega
      have hl := grid_preceding_loss (b (i+1)) (b i) (r-((i+1 : Nat) : Int)) w e
        (hR (i+1) hi) he (hB i hi) hg'
      have hi' : r-((i+1 : Nat) : Int)+1 = r-(i : Int) := by omega
      rw [hi'] at hl
      have hgi := hG i hj
      simp only [f, if_pos hj, base]
      omega
    · simp [f, hi] at hg
  have agreement := runningSum_congr f (fun i => g i - base i) N (by
    intro i hi
    simp [f, hi])
  have total := sum_with_allowance f allowance ha h0 h1 hp N
  rw [agreement, runningSum_sub] at total
  dsimp [base] at total
  omega


end MixedOctagon

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

private def halfSmooth (a : Nat) (t : Int) : Nat :=
    (if |2*(t-1)+1|≤(2*(a:Int)+1) then 1 else 0)+
    (if |2*t+1|≤(2*(a:Int)+1) then 2 else 0)+
    (if |2*(t+1)+1|≤(2*(a:Int)+1) then 1 else 0)

theorem half_smoothing_cell (a : Nat) (t : Int) :
    halfSmooth a t=clippedLength (-2*(a:Int)-2) (2*(a:Int)+2) (2*t-1) (2*t+3) := by
  unfold halfSmooth clippedLength
  split <;> split <;> split <;> simp only [abs_le,not_and_or,not_le] at * <;> omega

private theorem half_clip_cells (a : Nat) (lo : Int) (n : Nat) :
    (sumN (List.range n) (fun j=>halfSmooth a (lo+2*(j:Int))) : Int) =
      clipPrefix (-2*(a:Int)-2) (2*(a:Int)+2) (2*lo-1+4*(n:Int))-
      clipPrefix (-2*(a:Int)-2) (2*(a:Int)+2) (2*lo-1) := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    rw [window_range_append_value,Nat.cast_add,ih,half_smoothing_cell]
    rw [←clip_prefix_difference _ _ _ _ (by omega)]
    rw [show 2*(lo+2*(n:Int))-1=2*lo-1+4*(n:Int) by omega,
        show 2*(lo+2*(n:Int))+3=2*lo-1+4*((n+1:Nat):Int) by omega]
    omega

theorem half_parity_window_clip (a : Nat) (lo hi : Int) (hp : lo%2=hi%2) :
    sumN (List.range (((hi-lo)/2+1).toNat))
      (fun j=>halfSmooth a (lo+2*(j:Int))) =
    clippedLength (-2*(a:Int)-2) (2*(a:Int)+2) (2*lo-1) (2*hi+3) := by
  by_cases h : lo≤hi
  · apply Int.ofNat_inj.mp
    rw [half_clip_cells,←clip_prefix_difference _ _ _ _ (by omega)]
    have he : 2*lo-1+4*((((hi-lo)/2+1).toNat:Nat):Int)=2*hi+3 := by omega
    rw [he]
  · have hh : ((hi-lo)/2+1).toNat=0 := by omega
    rw [hh]
    change 0=clippedLength _ _ _ _
    unfold clippedLength
    omega

private def halfBandRow (a : Nat) (A B c d s : Int) : Nat :=
  let lo := max (c-s-1-A) (d+s-B)
  let hi := min (c-s-1+A) (d+s+B)
  sumN (List.range (((hi-lo)/2+1).toNat)) (fun j=>halfSmooth a (lo+2*(j:Int)))

private def halfBandLength (a : Nat) (A B α y : Int) : Nat :=
  clippedLength (-2*(a:Int)-2) (2*(a:Int)+2)
    (max (2*α-(2*y+1)-2*A-2) (2*α+(2*y+1)-2*B-2))
    (min (2*α-(2*y+1)+2*A+2) (2*α+(2*y+1)+2*B+2))

theorem half_band_row_length (a : Nat) (A B α β s : Int) (h : (A+B)%2=1) :
    halfBandRow a A B (α+β) (α-β) s=halfBandLength a A B α (s-β) := by
  unfold halfBandRow halfBandLength
  rw [half_parity_window_clip]
  · congr 1 <;> omega
  · omega

private theorem half_band_length_level (a : Nat) (A B α y : Int) (z : Nat) (hz : 0<z) :
    z≤halfBandLength a A B α y ↔
      (z:Int)≤4*(a:Int)+4 ∧ (z:Int)≤4*A+4 ∧ (z:Int)≤4*B+4 ∧
      |2*y+1-2*α|≤2*(a:Int)+2*A+4-z ∧
      |2*y+1+2*α|≤2*(a:Int)+2*B+4-z ∧
      |2*(2*y+1)|≤2*A+2*B+4-z := by
  unfold halfBandLength clippedLength
  simp only [abs_le]
  omega

private def halfLayerWindow (b : Nat) (β : Int) : List Int :=
  integerWindow (-(b:Int)-1-β) (2*b+2)

private theorem half_layer_mem (b : Nat) (β x : Int) :
    x∈halfLayerWindow b β ↔ |2*(x+β)+1|≤2*(b:Int)+1 := by
  unfold halfLayerWindow
  rw [mem_integer_window,abs_le]
  omega

set_option maxHeartbeats 1500000 in
private theorem half_band_level_dominance (a b : Nat) (A B α β : Int) (z : Nat) (hz : 0<z) :
    sumN (halfLayerWindow b β) (fun y=>if z≤halfBandLength a A B α y then 1 else 0)≤
    sumN (halfLayerWindow b 0) (fun y=>if z≤halfBandLength a A B 0 y then 1 else 0) := by
  let f := fun y : Int=>if z≤halfBandLength a A B α y then 1 else 0
  let g := fun y : Int=>if z≤halfBandLength a A B 0 y then 1 else 0
  let u := (2*(a:Int)+2*A+3-z)/2
  let v := (2*(a:Int)+2*B+3-z)/2
  let w := (2*A+2*B+2-z)/4
  let k := min (min u v) (min w (b:Int))
  have constraints (y : Int) (h : z≤halfBandLength a A B α y) :
      |2*(y-α)+1|≤2*u+1 ∧ |2*(y+α)+1|≤2*v+1 ∧ |2*y+1|≤2*w+1 := by
    obtain ⟨_,_,_,ha,hb,hc⟩ := (half_band_length_level a A B α y z hz).mp h
    simp only [abs_le] at *
    dsimp [u,v,w]
    omega
  change sumN (halfLayerWindow b β) f≤sumN (halfLayerWindow b 0) g
  by_cases hex : ∃ y : Int, y∈halfLayerWindow b β ∧ z≤halfBandLength a A B α y
  · obtain ⟨y,_,hy⟩ := hex
    obtain ⟨h0,h1,h2,_,_,_⟩ := (half_band_length_level a A B α y z hz).mp hy
    obtain ⟨hc₁,hc₂,hc₃⟩ := constraints y hy
    have hk : 0≤k := by
      have H (t r : Int) (h : |2*t+1|≤2*r+1) : 0≤r := by rw [abs_le] at h; omega
      have hu := H (y-α) u hc₁
      have hv := H (y+α) v hc₂
      have hw := H y w hc₃
      dsimp [k]
      omega
    let N := (2*k+2).toNat
    obtain ⟨shift,hshift⟩ : ∃ shift : Int, ∀ t∈halfLayerWindow b β, z≤halfBandLength a A B α t →
        |2*(t-shift)+1|≤2*k+1 := by
      rcases min_choice (min u v) (min w (b:Int)) with hk1|hk1
      · rcases min_choice u v with hkv|hkv
        · exact ⟨α,fun t _ h=>by dsimp [k]; rw [hk1,hkv]; exact (constraints t h).1⟩
        · exact ⟨-α,fun t _ h=>by dsimp [k]; rw [hk1,hkv,sub_neg_eq_add]; exact (constraints t h).2.1⟩
      · rcases min_choice w (b:Int) with hkv|hkv
        · exact ⟨0,fun t _ h=>by dsimp [k]; rw [hk1,hkv,sub_zero]; exact (constraints t h).2.2⟩
        · exact ⟨-β,fun t ht _=>by dsimp [k]; rw [hk1,hkv,sub_neg_eq_add]; exact (half_layer_mem _ _ _).mp ht⟩
    have hUpper : sumN (halfLayerWindow b β) f≤N := by
      rw [←show sumN (integerWindow (shift-k-1) N) (fun _=>1)=N by rw [layer_sum_const,window_length,Nat.mul_one]]
      apply layer_sum_subset _ _ _ _ (layer_window_nodup _ _)
      intro t ht hn
      have hgood : z≤halfBandLength a A B α t := by by_contra hb; exact hn (if_neg hb)
      have hh := abs_le.mp (hshift t ht hgood)
      refine ⟨(mem_integer_window _ _ _).mpr ?_,by simp [f,hgood]⟩
      dsimp [N]
      omega
    have hLower : N≤sumN (halfLayerWindow b 0) g := by
      rw [←show sumN (integerWindow (-k-1) N) (fun _=>1)=N by rw [layer_sum_const,window_length,Nat.mul_one]]
      apply layer_sum_subset _ _ _ _ (layer_window_nodup _ _)
      intro t ht _
      obtain ⟨hl,hh⟩ := (mem_integer_window _ _ _).mp ht
      have ht' : -k-1≤t ∧ t≤k := by dsimp [N] at hh; omega
      have hku : k≤u := by dsimp [k]; omega
      have hkv : k≤v := by dsimp [k]; omega
      have hkw : k≤w := by dsimp [k]; omega
      have hkb : k≤(b:Int) := by dsimp [k]; omega
      have hg : z≤halfBandLength a A B 0 t := by
        apply (half_band_length_level _ _ _ _ _ _ hz).mpr
        simp only [abs_le]
        refine ⟨h0,h1,h2,?_,?_,?_⟩ <;> dsimp [u,v,w] at hku hkv hkw <;> omega
      exact ⟨(half_layer_mem _ _ _).mpr (abs_le.mpr ⟨by omega,by omega⟩),by simp [g,hg]⟩
    exact le_trans hUpper hLower
  · have hh : sumN (halfLayerWindow b β) f=0 := by
      apply Nat.le_antisymm _ (Nat.zero_le _)
      change sumN _ _≤sumN ([] : List Int) (fun _=>0)
      apply layer_sum_subset _ _ _ _ (layer_window_nodup _ _)
      intro y hy hn
      have hgood : ¬ z≤halfBandLength a A B α y := fun h=>hex ⟨y,hy,h⟩
      exact False.elim (hn (if_neg hgood))
    rw [hh]
    exact Nat.zero_le _

theorem half_two_layer_centre (a b : Nat) (A B α β : Int) (h : (A+B)%2=1) :
    sumN (halfLayerWindow b 0) (halfBandRow a A B (α+β) (α-β))≤
    sumN (halfLayerWindow b 0) (halfBandRow a A B 0 0) := by
  have he : halfBandRow a A B 0 0=halfBandLength a A B 0 := by
    funext y
    simpa using half_band_row_length a A B 0 0 y h
  have he' : halfBandRow a A B (α+β) (α-β)=fun s=>halfBandLength a A B α (s-β) :=
    funext fun y=>half_band_row_length a A B α β y h
  rw [he,he']
  unfold halfLayerWindow
  rw [translated_window_sum]
  let M := 4*a+4
  have level (α : Int) (xs : List Int) :
      sumN xs (halfBandLength a A B α)=
        sumN (List.range M) (fun j=>sumN xs (fun x=>if j+1≤halfBandLength a A B α x then 1 else 0)) := by
    have h (x : Int) :
        halfBandLength a A B α x=sumN (List.range M) (fun j=>if j+1≤halfBandLength a A B α x then 1 else 0) := by
      have hh : halfBandLength a A B α x≤M := by dsimp [M,halfBandLength,clippedLength]; omega
      have he := (level_sum_range M _ hh).symm
      simpa only [show ∀ j n : Nat, j+1≤n ↔ j<n by intro j n; omega] using he
    calc
      _ = sumN xs (fun x=>sumN (List.range M) (fun j=>if j+1≤halfBandLength a A B α x then 1 else 0)) :=
        congrArg (sumN xs) (funext h)
      _ = _ := layer_sum_swap _ _ _
  rw [level,level]
  apply sumN_mono
  intro j hj
  simpa [halfLayerWindow] using half_band_level_dominance a b A B α β (j+1) (by omega)

#print axioms half_smoothing_cell
#print axioms half_parity_window_clip
#print axioms half_band_row_length
#print axioms half_two_layer_centre

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

private def halfWeight (m : Nat) (t : Int) : Nat := signedRowWeight (2*m+1) (2*t+1)

private theorem half_weight_support (m : Nat) (t : Int) (h : ¬ |2*t+1|≤2*(m:Int)+1) :
    halfWeight m t=0 := by
  unfold halfWeight signedRowWeight
  rw [if_neg]
  intro hh
  exact h (by push_cast at hh; exact hh.1)

private theorem oneDimensional_half (m : Nat) (t : Int) :
    oneDimensional (2*m+1) (2*t+1)=halfWeight m t := by
  by_cases ht : -(m:Int)-1≤t
  · let k:=((m:Int)+t+1).toNat
    have hk : (k:Int)=(m:Int)+t+1 := Int.toNat_of_nonneg (by omega)
    have harg : 2*(k:Int)-((2*m+1:Nat):Int)=2*t+1 := by omega
    rw [←harg,oneDimensional_binomial]
    have hr : ((↑(2*m+1)+ (2*(k:Int)-↑(2*m+1)))/2).toNat=k := by omega
    unfold halfWeight signedRowWeight
    rw [←harg,hr]
    by_cases h : |2*(k:Int)-((2*m+1:Nat):Int)|≤((2*m+1:Nat):Int)
    · rw [if_pos ⟨h,by omega⟩]
    · rw [if_neg (fun x=>h x.1),choosePascal_outside]
      rw [abs_le] at h
      omega
  · rw [oneDimensional_below,half_weight_support] <;> (try rw [abs_le]) <;> omega

private theorem half_layers (m : Nat) (t : Int) :
    halfWeight m t=sumN (List.range (m+1))
      (fun r=>if |2*t+1|≤2*(r:Int)+1 then oddLayerDrop m r else 0) :=
  signed_odd_row_layers _ _ (by omega)

theorem half_pascal_kernel (m : Nat) (t : Int) :
    halfWeight (m+1) t=halfWeight m (t-1)+2*halfWeight m t+halfWeight m (t+1) := by
  rw [←oneDimensional_half,show 2*(m+1)+1=(2*m+1)+1+1 by omega]
  change (oneDimensional (2*m+1) (2*t+1-1-1)+oneDimensional (2*m+1) (2*t+1-1+1))+
    (oneDimensional (2*m+1) (2*t+1+1-1)+oneDimensional (2*m+1) (2*t+1+1+1))=_
  simp only [show 2*t+1-1-1=2*(t-1)+1 by omega,show 2*t+1-1+1=2*t+1 by omega,
    show 2*t+1+1-1=2*t+1 by omega,show 2*t+1+1+1=2*(t+1)+1 by omega]
  rw [oneDimensional_half,oneDimensional_half,oneDimensional_half]
  omega

private theorem half_pascal_layers (m : Nat) (t : Int) :
    halfWeight (m+1) t =
      sumN (List.range (m+1)) (fun a=>oddLayerDrop m a*halfSmooth a t) := by
  rw [half_pascal_kernel,half_layers m (t-1),half_layers m t,half_layers m (t+1),
    ←layer_sum_mul_left,←layer_sum_add,←layer_sum_add]
  apply congrArg (sumN _)
  funext r
  by_cases h0 : |2*(t-1)+1|≤2*(r:Int)+1 <;> by_cases h1 : |2*t+1|≤2*(r:Int)+1 <;>
    by_cases h2 : |2*(t+1)+1|≤2*(r:Int)+1 <;> simp [halfSmooth,h0,h1,h2] <;> omega

private theorem half_window_cut (n b : Nat) (h : b≤n) (f : Int→Nat) :
    sumN (halfLayerWindow n 0) (fun s=>if |2*s+1|≤2*(b:Int)+1 then f s else 0)=sumN (halfLayerWindow b 0) f := by
  apply Nat.le_antisymm
  · apply layer_sum_subset _ _ _ _ (layer_window_nodup _ _)
    intro s _ hn
    by_cases hh : |2*s+1|≤2*(b:Int)+1
    · exact ⟨(half_layer_mem b 0 s).mpr (by simpa using hh),Nat.le_of_eq (if_pos hh)⟩
    · exact False.elim (hn (if_neg hh))
  · apply layer_sum_subset _ _ _ _ (layer_window_nodup _ _)
    intro s hs _
    have hh : |2*s+1|≤2*(b:Int)+1 := by simpa using (half_layer_mem b 0 s).mp hs
    exact ⟨(half_layer_mem n 0 s).mpr (by rw [add_zero]; omega),Nat.le_of_eq (if_pos hh).symm⟩

private def oddBandRow (m : Nat) (A B c d s : Int) : Nat :=
    sumN (binomialStride (max (c-s-1-A) (d+s-B)) (min (c-s-1+A) (d+s+B))) (halfWeight m)

private def oddBandWeighted (m n : Nat) (A B c d : Int) : Nat :=
    sumN (halfLayerWindow n 0) (fun s=>halfWeight n s*oddBandRow m A B c d s)

private def oddRectangleOK (A B c d t s : Int) : Prop :=
    (t+s+1-c)%2=A%2 ∧ |t+s+1-c|≤A ∧ |t-s-d|≤B

private instance (A B c d t s : Int) : Decidable (oddRectangleOK A B c d t s) := by
  unfold oddRectangleOK
  infer_instance

theorem half_binomial_row_filter (m : Nat) (A B c d s : Int)
    (hAB : (A+B)%2=1) (hcd : c%2=d%2) :
    oddBandRow m A B c d s=sumN (halfLayerWindow m 0)
      (fun t=>if oddRectangleOK A B c d t s then halfWeight m t else 0) := by
  let lo := max (c-s-1-A) (d+s-B)
  let hi := min (c-s-1+A) (d+s+B)
  have he (t : Int) : t∈binomialStride lo hi ↔ oddRectangleOK A B c d t s := by
    rw [binomial_stride_mem]
    unfold oddRectangleOK
    simp only [lo,hi,abs_le,max_le_iff,le_min_iff]
    omega
  unfold oddBandRow
  change sumN (binomialStride lo hi) _=_
  apply Nat.le_antisymm
  · apply layer_sum_subset _ _ _ _ (binomial_stride_nodup _ _)
    intro t ht hn
    have hrect := (he t).mp ht
    have hb : |2*t+1|≤2*(m:Int)+1 := by by_contra hb; exact hn (half_weight_support _ _ hb)
    exact ⟨(half_layer_mem m 0 t).mpr (by simpa using hb),Nat.le_of_eq (if_pos hrect).symm⟩
  · apply layer_sum_subset _ _ _ _ (layer_window_nodup _ _)
    intro t ht hn
    have hh : oddRectangleOK A B c d t s := by by_contra hb; exact hn (if_neg hb)
    exact ⟨(he t).mpr hh,Nat.le_of_eq (if_pos hh)⟩

private theorem half_weighted_expand (m n : Nat) (A B c d : Int) :
    oddBandWeighted (m+1) n A B c d=
      sumN (List.range (m+1)) (fun a=>sumN (List.range (n+1)) (fun b=>
        oddLayerDrop m a*oddLayerDrop n b*
          sumN (halfLayerWindow b 0) (halfBandRow a A B c d))) := by
  have hrow (s : Int) : oddBandRow (m+1) A B c d s=
      sumN (List.range (m+1)) (fun a=>oddLayerDrop m a*halfBandRow a A B c d s) := by
    unfold oddBandRow halfBandRow binomialStride
    simp_rw [sumN_map,half_pascal_layers,layer_sum_swap _ (List.range (m+1)),layer_sum_mul_left]
  unfold oddBandWeighted
  simp_rw [hrow,half_layers n]
  let xs := halfLayerWindow n 0
  let as := List.range (m+1)
  let bs := List.range (n+1)
  let H := fun (s : Int) (b : Nat)=>if |2*s+1|≤2*(b:Int)+1 then oddLayerDrop n b else 0
  let C := fun (a : Nat) (s : Int)=>oddLayerDrop m a*halfBandRow a A B c d s
  change sumN xs (fun s=>sumN bs (H s)*sumN as (fun a=>C a s))=_
  have h (s : Int) : sumN bs (H s)*sumN as (fun a=>C a s)=
      sumN as (fun a=>sumN bs (fun b=>H s b*C a s)) := by
    simp only [layer_sum_mul_right,layer_sum_mul_left]
  simp_rw [h,layer_sum_swap xs as,layer_sum_swap xs bs]
  apply congrArg (sumN as)
  funext a
  apply Nat.le_antisymm <;> apply sumN_mono <;> intro b hb
  all_goals
    have hbn : b≤n := by have := List.mem_range.mp hb; omega
    have he (s : Int) : H s b*C a s=
        (oddLayerDrop m a*oddLayerDrop n b)*(if |2*s+1|≤2*(b:Int)+1 then halfBandRow a A B c d s else 0) := by
      by_cases hh : |2*s+1|≤2*(b:Int)+1
      · simp only [H,C,if_pos hh]; ac_rfl
      · simp [H,hh]
    simp_rw [he,layer_sum_mul_left]
    rw [half_window_cut n b hbn]

private theorem half_weighted_positive (m n : Nat) (A B c d : Int) (hm : 0<m)
    (hAB : (A+B)%2=1) (hcd : c%2=d%2) :
    oddBandWeighted m n A B c d≤oddBandWeighted m n A B 0 0 := by
  cases m with
  | zero => omega
  | succ m =>
    let α := (c+d)/2
    let β := (c-d)/2
    have hc : α+β=c := by dsimp [α,β]; omega
    have hd : α-β=d := by dsimp [α,β]; omega
    rw [half_weighted_expand,half_weighted_expand]
    apply sumN_mono
    intro a _
    apply sumN_mono
    intro b _
    exact Nat.mul_le_mul_left _
      (by simpa only [hc,hd] using half_two_layer_centre a b A B α β hAB)

private theorem odd_rectangle_swap (m n : Nat) (A B c d : Int)
    (hAB : (A+B)%2=1) (hcd : c%2=d%2) :
    oddBandWeighted m n A B c d=oddBandWeighted n m A B c (-d) := by
  have hcd' : c%2=(-d)%2 := by omega
  unfold oddBandWeighted
  simp_rw [half_binomial_row_filter _ _ _ _ _ _ hAB hcd,
    half_binomial_row_filter _ _ _ _ _ _ hAB hcd',←layer_sum_mul_left]
  rw [layer_sum_swap (halfLayerWindow n 0) (halfLayerWindow m 0)]
  apply congrArg (sumN _)
  funext t
  apply congrArg (sumN _)
  funext s
  have h : oddRectangleOK A B c d t s ↔ oddRectangleOK A B c (-d) s t := by
    unfold oddRectangleOK
    simp only [abs_le]
    omega
  by_cases hh : oddRectangleOK A B c d t s
  · rw [if_pos hh,if_pos (h.mp hh),Nat.mul_comm]
  · rw [if_neg hh,if_neg (fun hg=>hh (h.mpr hg)),Nat.mul_zero,Nat.mul_zero]

private theorem odd_rectangle_singletons (A B c d : Int)
    (ha : 0≤A) (hb : 0≤B) (hAB : (A+B)%2=1) (hcd : c%2=d%2) :
    oddBandWeighted 0 0 A B c d≤oddBandWeighted 0 0 A B 0 0 := by
  have hwin : halfLayerWindow 0 0=[-1,0] := by decide
  have hw₁ : halfWeight 0 (-1)=1 := by decide
  have hw₀ : halfWeight 0 0=1 := by decide
  have bound (t s : Int) :
      (if oddRectangleOK A B c d t s then 1 else 0 : Nat)≤
      (if (t+s+1-c)%2=A%2 then 1 else 0) := by
    by_cases h : oddRectangleOK A B c d t s
    · rw [if_pos h,if_pos h.1]
    · rw [if_neg h]; exact Nat.zero_le _
  have hbase :
      oddBandWeighted 0 0 A B 0 0=2 := by
    unfold oddBandWeighted
    simp_rw [half_binomial_row_filter _ _ _ _ _ _ hAB rfl,hwin]
    simp only [sumN,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hw₁,hw₀,one_mul,Nat.add_zero]
    rcases (show A%2=0 ∨ A%2=1 by omega) with hh|hh
    · have h₁ : ¬oddRectangleOK A B 0 0 (-1) (-1) := by unfold oddRectangleOK; omega
      have h₂ : oddRectangleOK A B 0 0 0 (-1) := by unfold oddRectangleOK; simp only [abs_le]; omega
      have h₃ : oddRectangleOK A B 0 0 (-1) 0 := by unfold oddRectangleOK; simp only [abs_le]; omega
      have h₄ : ¬oddRectangleOK A B 0 0 0 0 := by unfold oddRectangleOK; omega
      rw [if_neg h₁,if_pos h₂,if_pos h₃,if_neg h₄]
    · have h₁ : oddRectangleOK A B 0 0 (-1) (-1) := by unfold oddRectangleOK; simp only [abs_le]; omega
      have h₂ : ¬oddRectangleOK A B 0 0 0 (-1) := by unfold oddRectangleOK; omega
      have h₃ : ¬oddRectangleOK A B 0 0 (-1) 0 := by unfold oddRectangleOK; omega
      have h₄ : oddRectangleOK A B 0 0 0 0 := by unfold oddRectangleOK; simp only [abs_le]; omega
      rw [if_pos h₁,if_neg h₂,if_neg h₃,if_pos h₄]
  rw [hbase]
  unfold oddBandWeighted
  simp_rw [half_binomial_row_filter _ _ _ _ _ _ hAB hcd,hwin]
  simp only [sumN,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hw₁,hw₀,one_mul,Nat.add_zero]
  have h0 := bound (-1) (-1)
  have h1 := bound 0 (-1)
  have h2 := bound (-1) 0
  have h3 := bound 0 0
  have h4 : (((-1:Int)+(-1)+1-c)%2= A%2) ↔ ((0+0+1-c)%2=A%2) := by omega
  have h5 : ((0+(-1)+1-c)%2=A%2) ↔ ((-1+0+1-c)%2=A%2) := by omega
  have h6 : ((0+0+1-c)%2=A%2) ↔ ¬((0+(-1)+1-c)%2=A%2) := by omega
  simp only [h4,h6] at h0
  simp only [←h5] at h2
  simp only [h6] at h3
  by_cases hh : (0+(-1)+1-c)%2=A%2 <;> simp only [hh,not_true_eq_false,not_false_eq_true,
    if_true,if_false] at h0 h1 h2 h3 <;> omega

theorem mixed_two_weighted_centre (m n : Nat) (A B c d : Int)
    (ha : 0≤A) (hb : 0≤B) (hAB : (A+B)%2=1) (hcd : c%2=d%2) :
    oddBandWeighted m n A B c d≤oddBandWeighted m n A B 0 0 := by
  by_cases hm : 0<m
  · exact half_weighted_positive m n A B c d hm hAB hcd
  · have hm' : m=0 := by omega
    subst m
    by_cases hn : 0<n
    · rw [odd_rectangle_swap 0 n A B c d hAB hcd,odd_rectangle_swap 0 n A B 0 0 hAB rfl,neg_zero]
      exact half_weighted_positive n 0 A B c (-d) hn hAB (by omega)
    · have hn' : n=0 := by omega
      subst n
      exact odd_rectangle_singletons A B c d ha hb hAB hcd

#print axioms half_pascal_kernel
#print axioms half_binomial_row_filter
#print axioms mixed_two_weighted_centre

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section
local instance : DecidableEq Counts := Classical.decEq _

private def halfDeviation (p : Fin 8) (k : Int) : Counts := fun q=>if q=p then 2*k+1 else 0

private theorem half_deviation_value (p : Fin 8) (k : Int) : halfDeviation p k p=2*k+1 := by
  simp [halfDeviation]

private theorem half_deviation_injective (p : Fin 8) : Function.Injective (halfDeviation p) := by
  intro u v h
  have hh := congrFun h p
  rw [half_deviation_value,half_deviation_value] at hh
  omega

private theorem half_choices_mapped (b : Cube) (p : Fin 8) (m : Nat)
    (hn : multiplicities b p=2*(m:Int)+1) (hout : ∀ q≠p, multiplicities b q=0) (d : Counts) :
    d∈uniqueSupport (choiceDeviations b) ↔
      d∈(halfLayerWindow m 0).map (halfDeviation p) := by
  rw [mem_uniqueSupport,labelled_occupation_admissible]
  constructor
  · intro hd
    have hl := (hd p).1
    have hh := (hd p).2
    rw [hn] at hl hh
    let k := d p/2
    have h2 : d p=2*k+1 := by unfold k; omega
    have he : halfDeviation p k=d := by
      funext q
      by_cases hp : q=p
      · subst q; rw [half_deviation_value,h2]
      · simp [halfDeviation,hp,admissible_off_support _ _ hd q (hout q hp)]
    refine List.mem_map.mpr ⟨k,(half_layer_mem _ _ _).mpr ?_,he⟩
    rw [add_zero,←h2]
    exact hl
  · intro hd
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hd
    have hh := (half_layer_mem _ _ _).mp hk
    intro q
    by_cases h : q=p
    · subst q
      rw [half_deviation_value,hn]
      exact ⟨by simpa using hh,by omega⟩
    · simp [halfDeviation,h,hout q h]

private theorem half_choice_weight (b : Cube) (p : Fin 8) (m : Nat)
    (hn : multiplicities b p=2*(m:Int)+1) (hout : ∀ q≠p, multiplicities b q=0)
    (k : Int) (hk : k∈halfLayerWindow m 0) :
    listMultiplicity (choiceDeviations b) (halfDeviation p k)=halfWeight m k := by
  have hmem := (half_choices_mapped b p m hn hout _).mpr (List.mem_map.mpr ⟨k,hk,rfl⟩)
  have hd := (labelled_occupation_admissible _ _).mp ((mem_uniqueSupport _ _).mp hmem)
  have hh := occupationCount_binomial b (halfDeviation p k) hd
  change listMultiplicity (choiceDeviations b) (halfDeviation p k)=_ at hh
  rw [hh]
  have hK : |2*k+1|≤2*(m:Int)+1 := by simpa using (half_layer_mem _ _ _).mp hk
  let f := fun q=>choosePascal (multiplicities b q).toNat (selectedAt b (halfDeviation p k) q)
  have hp : f p=halfWeight m k := by
    have hN : (2*(m:Int)+1).toNat=2*m+1 := by omega
    have hcast : ((2*m+1:Nat):Int)=2*(m:Int)+1 := by omega
    unfold halfWeight signedRowWeight f selectedAt
    rw [hn,half_deviation_value,hN,hcast,if_pos ⟨hK,by omega⟩]
  have hoff (q : Fin 8) (hq : q≠p) : f q=1 := by
    simp [f,hout q hq,selectedAt,halfDeviation,hq,choosePascal_zero]
  change product8 f=_
  rcases finEight p with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [product8,hp,hoff]

theorem odd_compensator_convolution (a b : Cube) (p : Fin 8) (m : Nat)
    (hn : multiplicities b p=2*(m:Int)+1) (hout : ∀ q≠p, multiplicities b q=0) (t : Score) :
    fibre (b++a) t=sumN (halfLayerWindow m 0)
      (fun k=>halfWeight m k*fibre a (t-moment (halfDeviation p k))) := by
  simp only [fibre,List.map_append,signed_append_shift,shiftSum_choiceScores,
    ←score_choice_is_moment,sumN_map]
  rw [sumN_by_uniqueSupport (choiceDeviations b)]
  let xs := uniqueSupport (choiceDeviations b)
  let ks := halfLayerWindow m 0
  let ys := ks.map (halfDeviation p)
  let f := fun d=>listMultiplicity (choiceDeviations b) d*signed (a.map cubeScore) (t-moment d)
  have hy : ys.Nodup := layer_nodup_map _ (half_deviation_injective p) _ (layer_window_nodup _ _)
  have hsame : sumN xs f=sumN ys f := by
    apply Nat.le_antisymm
    · exact layer_sum_subset _ _ _ _ (nodup_uniqueSupport _) (fun d hd _=>
        ⟨(half_choices_mapped b p m hn hout d).mp hd,Nat.le_refl _⟩)
    · exact layer_sum_subset _ _ _ _ hy (fun d hd _=>
        ⟨(half_choices_mapped b p m hn hout d).mpr hd,Nat.le_refl _⟩)
  change sumN xs f=_
  rw [hsame,show ys=ks.map (halfDeviation p) from rfl,sumN_map]
  apply Nat.le_antisymm <;> apply sumN_mono <;> intro k hk <;>
    simp [f,half_choice_weight b p m hn hout k hk]

private theorem half_moment_scale (p : Fin 8) (k : Int) :
    moment (halfDeviation p k)=fun j=>(2*k+1)*cubeScore p j := by
  funext j
  have he (q : Fin 8) : halfDeviation p k q=(2*k+1)*unitProfile p q := by
    by_cases h : q=p <;> simp [halfDeviation,unitProfile,h]
  rcases finFour j with rfl|rfl|rfl|rfl <;>
    norm_num [moment,cubeScore,he,Int.mul_add]

private theorem half_moment_coords (w : Fin 256) (hw : tetraWords.contains w.val)
    (j i : Fin 4) (k : Int) :
    tetraTwiceCoord w.val (moment (halfDeviation (singletonOpposite w.val j) k)) i=(2*k+1)*tetraCompSign j i := by
  rw [half_moment_scale,tetra_twice_coord_scale]
  congr 1
  rcases tetra_mask_cases w hw with h|h
  · rw [h]; exact comp_coordinate_table true j i
  · rw [h]; exact comp_coordinate_table false j i

private theorem mixed_target_phase (w : Fin 256) (hw : tetraWords.contains w.val)
    (x y z : Int) (i : Fin 4) :
    tetraTwiceCoord w.val (doubledTarget x y z) i%4=2*((x+y+z)%2) := by
  rcases tetra_mask_cases w hw with hh|hh <;>
    rcases finFour i with rfl|rfl|rfl|rfl <;>
    norm_num [tetraTwiceCoord,hh,doubledTarget] <;> omega

#print axioms odd_compensator_convolution
#print axioms half_moment_coords
#print axioms mixed_target_phase

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

private def mixedDrop (n r : Nat) : Nat :=
    if n%2=0 then evenBandDrop (n/2) r else oddLayerDrop (n/2) r

private def mixedRowOK (n r : Nat) (d : Int) : Prop :=
    d%2=(n:Int)%2 ∧ |d|≤2*(r:Int)+(n:Int)%2

private instance (n r : Nat) (d : Int) : Decidable (mixedRowOK n r d) := by
  unfold mixedRowOK
  infer_instance

private theorem signedRowWeight_even (m : Nat) (t : Int) :
    signedRowWeight (2*m) (2*t)=evenRowWeight m t := by
  unfold signedRowWeight evenRowWeight
  have h : |2*t|≤((2*m:Nat):Int) ∧ (2*t)%2=((2*m:Nat):Int)%2 ↔ |t|≤(m:Int) := by
    simp only [abs_le]
    omega
  have he : (((2*m:Nat):Int)+2*t)/2=(m:Int)+t := by omega
  simp only [h,he]

private theorem mixed_row_layers (n : Nat) (d : Int) :
    signedRowWeight n d=sumN (List.range (n/2+1))
      (fun r=>if mixedRowOK n r d then mixedDrop n r else 0) := by
  let m:=n/2
  have h0 : n=2*m ∨ n=2*m+1 := by dsimp [m]; omega
  by_cases hp : d%2=(n:Int)%2
  · rcases h0 with h|h
    · let t := d/2
      have hd : d=2*t := by dsimp [t]; omega
      have hm : (2*m)/2=m := by omega
      rw [h,hm,hd,signedRowWeight_even,even_row_band_layers]
      apply congrArg (sumN _)
      funext r
      have HH : mixedRowOK (2*m) r (2*t) ↔ |t|≤(r:Int) := by unfold mixedRowOK; simp only [abs_le]; omega
      have HB : mixedDrop (2*m) r=evenBandDrop m r := by unfold mixedDrop; rw [if_pos (by omega),hm]
      simp only [HH,HB]
    · have hp' : d%2=1 := by omega
      have hm : (2*m+1)/2=m := by omega
      rw [h,hm,signed_odd_row_layers _ _ hp']
      apply congrArg (sumN _)
      funext r
      have HH : mixedRowOK (2*m+1) r d ↔ |d|≤2*(r:Int)+1 := by unfold mixedRowOK; omega
      have HB : mixedDrop (2*m+1) r=oddLayerDrop m r := by unfold mixedDrop; rw [if_neg (by omega),hm]
      simp only [HH,HB]
  · have hh (r : Nat) : ¬mixedRowOK n r d := fun h=>hp h.1
    simp [signedRowWeight,hp,hh,layer_sum_const]

private def mixedInside (n : Fin 4→Nat) (d : Fin 4→Int) (r : Fin 4→Nat) : Prop :=
    ∀ i, mixedRowOK (n i) (r i) (d i)

private instance (n : Fin 4→Nat) (d : Fin 4→Int) (r : Fin 4→Nat) : Decidable (mixedInside n d r) := by
  unfold mixedInside
  infer_instance

private def mixedQuadDrop (n r : Fin 4→Nat) : Nat := product4 (fun i=>mixedDrop (n i) (r i))

theorem mixed_product_layers (n : Fin 4→Nat) (d : Fin 4→Int) :
    product4 (fun i=>signedRowWeight (n i) (d i))=
      quadLayer (fun i=>n i/2) (fun r=>if mixedInside n d r then mixedQuadDrop n r else 0) := by
  let f := fun (i : Fin 4) r=>if mixedRowOK (n i) r (d i) then mixedDrop (n i) r else 0
  let R := fun i : Fin 4=>List.range (n i/2+1)
  have he (i : Fin 4) : signedRowWeight (n i) (d i)=sumN (R i) (f i) := mixed_row_layers _ _
  have hprod :
      product4 (fun i=>sumN (R i) (f i))=
      sumN (R 0) (fun a=>sumN (R 1) (fun b=>sumN (R 2) (fun c=>sumN (R 3) (fun d=>
        f 0 a*f 1 b*f 2 c*f 3 d)))) := by
    simp only [product4,layer_sum_mul_left,layer_sum_mul_right]
  simp only [he]
  rw [hprod]
  unfold quadLayer
  apply congrArg (sumN (R 0)); funext a
  apply congrArg (sumN (R 1)); funext b
  apply congrArg (sumN (R 2)); funext c
  apply congrArg (sumN (R 3)); funext e
  obtain ⟨h0,h1,h2,h3⟩ := radius_four_eq a b c e
  by_cases hh : mixedInside n d (radiusFour a b c e)
  · have ha := hh 0
    have hb := hh 1
    have hc := hh 2
    have hd := hh 3
    rw [h0] at ha; rw [h1] at hb; rw [h2] at hc; rw [h3] at hd
    simp only [f,if_pos ha,if_pos hb,if_pos hc,if_pos hd,if_pos hh,mixedQuadDrop,product4,h0,h1,h2,h3]
  · have hnot : ∃ i, ¬mixedRowOK (n i) (radiusFour a b c e i) (d i) := not_forall.mp hh
    obtain ⟨i,hi⟩ := hnot
    dsimp only
    rw [if_neg hh]
    rcases finFour i with rfl|rfl|rfl|rfl
    · rw [h0] at hi; simp [f,hi]
    · rw [h1] at hi; simp [f,hi]
    · rw [h2] at hi; simp [f,hi]
    · rw [h3] at hi; simp [f,hi]

#print axioms mixed_product_layers

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

private def mixedTwoLinear (m n : Nat) (f : Int→Int→Nat) : Nat :=
  sumN (halfLayerWindow n 0) (fun s=>halfWeight n s*
    sumN (halfLayerWindow m 0) (fun t=>halfWeight m t*f t s))

private def mixedTwoDev (δ : Fin 4→Int) (t s : Int) (i : Fin 4) : Int :=
  if i=2 then -t+s-δ i else if i=3 then t-s-δ i else t+s+1-δ i

private def mixedTakenRadius (n r : Fin 4→Nat) (i : Fin 4) : Int := 2*(r i:Int)+(n i:Int)%2

private def sameMixedPhase (n : Fin 4→Nat) : Prop :=
  (n 0:Int)%2=(n 1:Int)%2 ∧ (n 2:Int)%2=(n 3:Int)%2 ∧ (n 0:Int)%2≠(n 2:Int)%2

private theorem mixed_two_rows (n r : Fin 4→Nat) (δ : Fin 4→Int) (t s : Int) :
    mixedInside n (mixedTwoDev δ t s) r ↔
      mixedRowOK (n 0) (r 0) (t+s+1-δ 0) ∧ mixedRowOK (n 1) (r 1) (t+s+1-δ 1) ∧
      mixedRowOK (n 2) (r 2) (-t+s-δ 2) ∧ mixedRowOK (n 3) (r 3) (t-s-δ 3) := by
  constructor
  · intro h
    exact ⟨by simpa [mixedTwoDev] using h 0,by simpa [mixedTwoDev] using h 1,
      by simpa [mixedTwoDev] using h 2,by simpa [mixedTwoDev] using h 3⟩
  · rintro ⟨h0,h1,h2,h3⟩ i
    rcases finFour i with rfl|rfl|rfl|rfl <;> simpa [mixedTwoDev] using (by assumption)

private theorem mixed_two_centre_rows (n r : Fin 4→Nat) (hn : sameMixedPhase n) (t s : Int) :
    mixedInside n (mixedTwoDev 0 t s) r ↔
      oddRectangleOK (min (mixedTakenRadius n r 0) (mixedTakenRadius n r 1))
        (min (mixedTakenRadius n r 2) (mixedTakenRadius n r 3)) 0 0 t s := by
  rw [mixed_two_rows]
  obtain ⟨h0,h1,h01⟩ := hn
  unfold mixedRowOK mixedTakenRadius oddRectangleOK
  simp only [Pi.zero_apply,sub_zero,abs_le,le_min_iff,max_le_iff]
  rcases min_choice (2*(r 0:Int)+(n 0:Int)%2) (2*(r 1:Int)+(n 1:Int)%2) with hh|hh <;>
    rw [hh] <;> omega

set_option maxHeartbeats 1500000 in
private theorem mixed_two_layer_uniform (m n : Nat) (q r : Fin 4→Nat) (hn : sameMixedPhase q)
    (δ : Fin 4→Int) (hδ : ∀ i, δ i%2=δ 0%2) :
    mixedTwoLinear m n (fun t s=>if mixedInside q (mixedTwoDev δ t s) r then 1 else 0)≤
      mixedTwoLinear m n (fun t s=>if mixedInside q (mixedTwoDev 0 t s) r then 1 else 0) := by
  let R := mixedTakenRadius q r
  let A := min (R 0) (R 1)
  let B := min (R 2) (R 3)
  let c := if R 0≤R 1 then δ 0 else δ 1
  let d := if R 2≤R 3 then -δ 2 else δ 3
  have ha : 0≤A := by dsimp [A,R,mixedTakenRadius]; omega
  have hb : 0≤B := by dsimp [B,R,mixedTakenRadius]; omega
  obtain ⟨h0,h1,h01⟩ := hn
  have hA : A%2=(q 0:Int)%2 := by dsimp [A,R,mixedTakenRadius]; omega
  have hB : B%2=(q 2:Int)%2 := by dsimp [B,R,mixedTakenRadius]; omega
  have hAB : (A+B)%2=1 := by omega
  have hcd : c%2=d%2 := by
    have hδ1 := hδ 1
    have hδ2 := hδ 2
    have hδ3 := hδ 3
    dsimp [c,d]
    split <;> split <;> omega
  have hsub (t s : Int) (h : mixedInside q (mixedTwoDev δ t s) r) :
      oddRectangleOK A B c d t s := by
    obtain ⟨hh0,hh1,hh2,hh3⟩ := (mixed_two_rows _ _ _ _ _).mp h
    have ha (t : Fin 4) : R t%2=(q t:Int)%2 := by dsimp [R,mixedTakenRadius]; omega
    have hAA : A=(if R 0≤R 1 then R 0 else R 1) := by unfold A; split <;> omega
    have hBB : B=(if R 2≤R 3 then R 2 else R 3) := by unfold B; split <;> omega
    unfold oddRectangleOK
    rw [hAA,hBB]
    dsimp [c,d]
    by_cases hA : R 0≤R 1 <;> by_cases hB : R 2≤R 3
    all_goals
      simp only [hA,hB,if_true,if_false]
      unfold mixedRowOK at hh0 hh1 hh2 hh3
      simp only [abs_le]
      simp only [abs_le] at hh0 hh1 hh2 hh3
      dsimp [R,mixedTakenRadius] at *
      omega
  have hc : mixedTwoLinear m n (fun t s=>if mixedInside q (mixedTwoDev 0 t s) r then 1 else 0)=
      oddBandWeighted m n A B 0 0 := by
    unfold oddBandWeighted mixedTwoLinear
    apply congrArg (sumN _)
    funext s
    rw [half_binomial_row_filter _ _ _ _ _ _ hAB rfl]
    congr 1
    apply congrArg (sumN _)
    funext t
    dsimp only
    have hh := mixed_two_centre_rows q r ⟨h0,h1,h01⟩ t s
    by_cases h : mixedInside q (mixedTwoDev 0 t s) r
    · rw [if_pos h,if_pos (hh.mp h),Nat.mul_one]
    · rw [if_neg h,if_neg (fun h'=>h (hh.mpr h')),Nat.mul_zero]
  rw [hc]
  refine le_trans ?_ (mixed_two_weighted_centre m n A B c d ha hb hAB hcd)
  unfold oddBandWeighted mixedTwoLinear
  apply sumN_mono
  intro s _
  apply Nat.mul_le_mul_left
  rw [half_binomial_row_filter _ _ _ _ _ _ hAB hcd]
  apply sumN_mono
  intro t _
  dsimp only
  by_cases h : mixedInside q (mixedTwoDev δ t s) r
  · rw [if_pos h,if_pos (hsub t s h),Nat.mul_one]
  · rw [if_neg h,Nat.mul_zero]
    exact Nat.zero_le _

private theorem mixed_two_layers (m n : Nat) (q : Fin 4→Nat) (δ : Fin 4→Int) :
    mixedTwoLinear m n (fun t s=>product4 (fun i=>signedRowWeight (q i) (mixedTwoDev δ t s i))) =
      quadLayer (fun i=>q i/2) (fun r=>mixedQuadDrop q r*
        mixedTwoLinear m n (fun t s=>if mixedInside q (mixedTwoDev δ t s) r then 1 else 0)) := by
  let Q := fun i=>q i/2
  let F := fun t s r=>if mixedInside q (mixedTwoDev δ t s) r then 1 else 0
  have h (t s : Int) :
      product4 (fun i=>signedRowWeight (q i) (mixedTwoDev δ t s i))=
        quadLayer Q (fun r=>mixedQuadDrop q r*F t s r) := by
    rw [mixed_product_layers]
    apply congrArg (quadLayer Q)
    funext r
    by_cases hh : mixedInside q (mixedTwoDev δ t s) r <;> simp [F,hh]
  have commute {β : Type} (ls : List β) (w : β→Nat) (f : β→(Fin 4→Nat)→Nat) :
      sumN ls (fun x=>w x*quadLayer Q (fun r=>mixedQuadDrop q r*f x r)) =
        quadLayer Q (fun r=>mixedQuadDrop q r*sumN ls (fun x=>w x*f x r)) := by
    have he : (fun x=>w x*quadLayer Q (fun r=>mixedQuadDrop q r*f x r)) =
        fun x=>quadLayer Q (fun r=>mixedQuadDrop q r*(w x*f x r)) := by
      funext x
      rw [←quad_layer_scale]
      apply congrArg (quadLayer Q)
      funext r
      ac_rfl
    rw [he,quad_layer_exchange]
    simp_rw [layer_sum_mul_left]
  unfold mixedTwoLinear
  simp_rw [h,commute]
  rfl

#print axioms mixed_two_layer_uniform
#print axioms mixed_two_layers

private theorem mixed_two_fibre_rows (a b c : Cube) (w : Fin 256) (hw : tetraWords.contains w.val)
    (m n : Nat) (q : Fin 4→Nat)
    (ha : ∀ i, multiplicities a (tetraProfile w.val i)=(q i:Int))
    (hao : ∀ u : Fin 8, bit w.val u.val=0 → multiplicities a u=0)
    (hb : multiplicities b (singletonOpposite w.val 2)=2*(m:Int)+1)
    (hbo : ∀ u≠singletonOpposite w.val 2, multiplicities b u=0)
    (hc : multiplicities c (singletonOpposite w.val 3)=2*(n:Int)+1)
    (hco : ∀ u≠singletonOpposite w.val 3, multiplicities c u=0)
    (v : Score) (hv : ∀ i, tetraTwiceCoord w.val v i%2=0) :
    fibre (c++(b++a)) v=mixedTwoLinear m n (fun t s=>
      product4 (fun i=>signedRowWeight (q i) (mixedTwoDev (fun i=>tetraTwiceCoord w.val v i/2) t s i))) := by
  let T (j : Fin 4) (k : Int) := moment (halfDeviation (singletonOpposite w.val j) k)
  let V (t s : Int) := v-T 3 s-T 2 t
  have hcoord (i : Fin 4) (t s : Int) :
      tetraTwiceCoord w.val (V t s) i =
        tetraTwiceCoord w.val v i-(2*s+1)*tetraCompSign 3 i-(2*t+1)*tetraCompSign 2 i := by
    dsimp [V,T]
    rw [tetra_twice_coord_sub,tetra_twice_coord_sub,half_moment_coords w hw,half_moment_coords w hw]
  have hrow (t s : Int) : fibre a (V t s)=
      product4 (fun i=>signedRowWeight (q i) (mixedTwoDev (fun i=>tetraTwiceCoord w.val v i/2) t s i)) := by
    have hpar (i : Fin 4) : tetraTwiceCoord w.val (V t s) i%2=0 := by
      rw [hcoord]
      have h := hv i
      rcases finFour i with rfl|rfl|rfl|rfl <;> norm_num [tetraCompSign] at * <;> omega
    rw [signed_tetra_row_product a w hw _ ha hao _ hpar]
    congr 1
    funext i
    rw [hcoord]
    have he : (tetraTwiceCoord w.val v i-(2*s+1)*tetraCompSign 3 i-(2*t+1)*tetraCompSign 2 i)/2=
        -mixedTwoDev (fun i=>tetraTwiceCoord w.val v i/2) t s i := by
      have h := hv i
      rcases finFour i with rfl|rfl|rfl|rfl <;> norm_num [tetraCompSign,mixedTwoDev] <;> omega
    rw [he,signed_row_symmetric]
  unfold mixedTwoLinear
  rw [odd_compensator_convolution (b++a) c _ n hc hco]
  apply congrArg (sumN _)
  funext s
  change halfWeight n s*fibre (b++a) (v-T 3 s)=_
  rw [odd_compensator_convolution a b _ m hb hbo]
  congr 1
  apply congrArg (sumN _)
  funext t
  change halfWeight m t*fibre a (V t s)=_
  rw [hrow]

/-- Mixed two-compensator comparison for every half-cardinality target,
including two singleton compensators. -/
theorem mixed_two_compensator_fibre (a b c : Cube) (w : Fin 256) (hw : tetraWords.contains w.val)
    (m n : Nat) (q : Fin 4→Nat) (hphase : sameMixedPhase q)
    (ha : ∀ i, multiplicities a (tetraProfile w.val i)=(q i:Int))
    (hao : ∀ u : Fin 8, bit w.val u.val=0 → multiplicities a u=0)
    (hb : multiplicities b (singletonOpposite w.val 2)=2*(m:Int)+1)
    (hbo : ∀ u≠singletonOpposite w.val 2, multiplicities b u=0)
    (hc : multiplicities c (singletonOpposite w.val 3)=2*(n:Int)+1)
    (hco : ∀ u≠singletonOpposite w.val 3, multiplicities c u=0)
    (x y z : Int) :
    fibre (c++(b++a)) (doubledTarget x y z)≤fibre (c++(b++a)) 0 := by
  let δ := fun i=>tetraTwiceCoord w.val (doubledTarget x y z) i/2
  have hδ (i : Fin 4) : δ i%2=δ 0%2 := by
    have hh := mixed_target_phase w hw x y z i
    have h0 := mixed_target_phase w hw x y z 0
    dsimp [δ]
    omega
  have hv (i : Fin 4) : tetraTwiceCoord w.val (doubledTarget x y z) i%2=0 := by
    have hh := mixed_target_phase w hw x y z i
    omega
  let conv := mixed_two_fibre_rows a b c w hw m n q ha hao hb hbo hc hco
  rw [conv _ hv,conv 0 (by intro i; rw [tetra_twice_coord_zero]; rfl)]
  have hzero : (fun i=>tetraTwiceCoord w.val 0 i/2)=0 := by funext i; simp [tetra_twice_coord_zero]
  rw [hzero,mixed_two_layers m n q δ,mixed_two_layers m n q 0]
  apply quad_layer_mono
  intro r
  exact Nat.mul_le_mul_left _ (mixed_two_layer_uniform m n q r hphase δ hδ)

#print axioms mixed_two_compensator_fibre

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

private theorem fe111_support_bits (p : Fin 8) :
    bit 111 p.val=(if p=(2:Fin 8) ∨ p=1 then 1 else bit 105 p.val) :=
  (by decide : ∀ p : Fin 8, bit 111 p.val=(if p=(2:Fin 8) ∨ p=1 then 1 else bit 105 p.val)) p

private theorem fe111_word_bits (w : Nat) (hw : w=15 ∨ w=102) :
    bit w 1=1 ∧ bit w 2=1 ∧
      bit w 0=bit w 3 ∧ bit w 5=bit w 6 ∧ bit w 0≠bit w 5 := by
  rcases hw with rfl|rfl <;> decide

set_option maxHeartbeats 1500000 in
private theorem fe111_doubled (xs : Cube) (x y z : Int)
    (hs : cfSupportMask (multiplicities xs)=111)
    (hw : parityBits (multiplicities xs)=15 ∨ parityBits (multiplicities xs)=102) :
    fibre xs (doubledTarget x y z)≤fibre xs 0 := by
  let a := xs.filter (fun p=>decide (bit 105 p.val=1))
  let b := xs.filter (fun p=>decide (p=(2:Fin 8)))
  let c := xs.filter (fun p=>decide (p=(1:Fin 8)))
  have hA (p : Fin 8) : multiplicities a p=if bit 105 p.val=1 then multiplicities xs p else 0 := by
    simpa [a] using filter_multiplicities xs (fun p=>decide (bit 105 p.val=1)) p
  have hB (p : Fin 8) : multiplicities b p=if p=(2:Fin 8) then multiplicities xs p else 0 := by
    simpa [b] using filter_multiplicities xs (fun p=>decide (p=(2:Fin 8))) p
  have hC (p : Fin 8) : multiplicities c p=if p=(1:Fin 8) then multiplicities xs p else 0 := by
    simpa [c] using filter_multiplicities xs (fun p=>decide (p=(1:Fin 8))) p
  have hperm : (c++(b++a)).Perm xs := by
    apply List.perm_iff_count.mpr
    intro p
    apply Int.ofNat_inj.mp
    rw [multiplicities_count,multiplicities_count,multiplicities_append,multiplicities_append,
      Pi.add_apply,Pi.add_apply,hA,hB,hC]
    by_cases hpu : p=(2:Fin 8)
    · subst p
      simp [bit]
    · by_cases hpv : p=(1:Fin 8)
      · subst p
        simp [bit]
      · by_cases h1 : bit 105 p.val=1
        · simp [hpu,hpv,h1]
        · have hb := bits_range 105 p.val
          have h0 : bit 105 p.val=0 := by omega
          have hc0 := fe111_support_bits p
          simp [hpu,hpv,h0] at hc0
          have hz := zero_multiplicity_of_mask_zero xs p (hs ▸ hc0)
          simp [hpu,hpv,h1,hz]
  let w : Fin 256 := ⟨105,by decide⟩
  have ht : tetraWords.contains w.val := by decide
  let m := (multiplicities xs 2/2).toNat
  let n := (multiplicities xs 1/2).toNat
  let q := fun i=> (multiplicities a (tetraProfile w.val i)).toNat
  have hpar (p : Fin 8) : multiplicities xs p%2=(bit (parityBits (multiplicities xs)) p.val:Int) :=
    (parityBits_at _ p).symm
  have ⟨hw1,hw2,h01,h23,hdiff⟩ := fe111_word_bits _ hw
  have hp1 : multiplicities xs 1%2=1 := by rw [hpar]; exact_mod_cast hw1
  have hp2 : multiplicities xs 2%2=1 := by rw [hpar]; exact_mod_cast hw2
  have hm : multiplicities b (singletonOpposite w.val 2)=2*(m:Int)+1 := by
    change multiplicities b 2=_
    rw [hB,if_pos rfl]
    have h := multiplicities_nonneg xs 2
    dsimp [m]
    omega
  have hn : multiplicities c (singletonOpposite w.val 3)=2*(n:Int)+1 := by
    change multiplicities c 1=_
    rw [hC,if_pos rfl]
    have h := multiplicities_nonneg xs 1
    dsimp [n]
    omega
  have boq : ∀ u≠singletonOpposite w.val 2, multiplicities b u=0 := by
    intro u hu
    change u≠2 at hu
    rw [hB,if_neg hu]
  have coq : ∀ u≠singletonOpposite w.val 3, multiplicities c u=0 := by
    intro u hu
    change u≠1 at hu
    rw [hC,if_neg hu]
  have hAo (p : Fin 8) (hp : bit w.val p.val=0) : multiplicities a p=0 := by
    rw [hA,if_neg (by change bit 105 p.val=0 at hp; omega)]
  have hAq (i : Fin 4) : multiplicities a (tetraProfile w.val i)=(q i:Int) :=
    (Int.toNat_of_nonneg (multiplicities_nonneg _ _)).symm
  have hqpar (i : Fin 4) : (q i:Int)%2=(bit (parityBits (multiplicities xs)) (tetraProfile w.val i).val:Int) := by
    rw [←hAq,hA,if_pos (tetraProfile_inside w ht i),hpar]
  have hphase : sameMixedPhase q := by
    unfold sameMixedPhase
    rw [hqpar,hqpar,hqpar,hqpar]
    change (bit _ 0:Int)=(bit _ 3:Int) ∧ (bit _ 5:Int)=(bit _ 6:Int) ∧ (bit _ 0:Int)≠(bit _ 5:Int)
    exact ⟨by exact_mod_cast h01,by exact_mod_cast h23,by exact_mod_cast hdiff⟩
  have hres := mixed_two_compensator_fibre a b c w ht m n q hphase hAq hAo hm boq hn coq x y z
  simpa only [fibre,signed_perm (hperm.map cubeScore)] using hres

/-- Both six-profile F-e representatives, for arbitrary multiplicities
and every half-cardinality target. -/
theorem fe_six_representatives (xs : Cube) (t : Score) (ht : t 3=0)
    (hc : 0<fibre xs 0) (hs : cfSupportMask (multiplicities xs)=111)
    (hw : parityBits (multiplicities xs)=15 ∨ parityBits (multiplicities xs)=102) :
    fibre xs t≤fibre xs 0 := by
  by_cases hv : 0<fibre xs t
  · rw [half_cardinality_target xs t hc hv ht]
    exact fe111_doubled xs _ _ _ hs hw
  · omega

#print axioms fe_six_representatives

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

/-- The two remaining seven-profile representatives. -/
def CF3FeSeven : Prop :=
  ∀ a : Cube, cfSupportMask (multiplicities a)=127 →
    (parityBits (multiplicities a)=15 ∨ parityBits (multiplicities a)=60) →
    ∀ v : Score, v 3=0 → 0<fibre a 0 → fibre a v≤fibre a 0

theorem cf3_fe_from_seven (h : CF3FeSeven) : CF3FeRepresentatives := by
  intro a hp v hv hc
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with hp|hp|hp|hp
  · exact fe_six_representatives a v hv hc (congrArg Prod.fst hp) (Or.inl (congrArg Prod.snd hp))
  · exact fe_six_representatives a v hv hc (congrArg Prod.fst hp) (Or.inr (congrArg Prod.snd hp))
  · exact h a (congrArg Prod.fst hp) (Or.inl (congrArg Prod.snd hp)) v hv hc
  · exact h a (congrArg Prod.fst hp) (Or.inr (congrArg Prod.snd hp)) v hv hc

theorem cf3_half_cardinality_from_fe_seven (h : CF3FeSeven)
    (xs : Cube) (t : Score) (ht : t 3=0) (hc : 0<fibre xs 0) : fibre xs t≤fibre xs 0 :=
  cf3_half_cardinality_from_fe (cf3_fe_from_seven h) xs t ht hc

#print axioms cf3_fe_from_seven
#print axioms cf3_half_cardinality_from_fe_seven

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

private def halfRowBounds (b c e u w x : Int) : Int×Int :=
  (max (-b-1) (max (u-1-c-x) (x-w-e)),min b (min (u-1+c-x) (x-w+e)))

private def halfRow (b c e u w x : Int) : Nat :=
  let (l,h) := halfRowBounds b c e u w x
  (h-l+1).toNat

/-- x and y index the physical coordinates x+1/2 and y+1/2.
The axial half-widths are a+1/2 and b+1/2. -/
def halfOctagonMass (a b c e u w : Int) : Nat :=
  sumN (integerWindow (-a-1) (2*a+2).toNat) (halfRow b c e u w)

theorem half_octagon_actual (a b c e u w : Int) :
    halfOctagonMass a b c e u w=
      gridMass (integerWindow (-a-1) (2*a+2).toNat) (integerWindow (-b-1) (2*b+2).toNat)
        (diagonalBands c e (u-1) w) := by
  unfold halfOctagonMass gridMass
  apply congrArg (sumN _)
  funext x
  rcases hxy : halfRowBounds b c e u w x with ⟨l,h⟩
  have hl : l=max (-b-1) (max (u-1-c-x) (x-w-e)) := congrArg Prod.fst hxy |>.symm
  have hh : h=min b (min (u-1+c-x) (x-w+e)) := congrArg Prod.snd hxy |>.symm
  have he (y : Int) (hy : y∈integerWindow (-b-1) (2*b+2).toNat) :
      diagonalBands c e (u-1) w x y ↔ l≤y ∧ y≤h := by
    rw [mem_integer_window] at hy
    unfold diagonalBands
    simp only [abs_le]
    rw [hl,hh]
    omega
  let X := integerWindow (-b-1) (2*b+2).toNat
  have hsum : sumN X (fun y=>if diagonalBands c e (u-1) w x y then 1 else 0)=
      sumN X (fun y=>if l≤y ∧ y≤h then 1 else 0) := by
    apply Nat.le_antisymm <;> apply sumN_mono <;> intro y hy <;> simp only [he y hy,le_refl]
  rw [halfRow,hxy]
  change _=sumN X _
  rw [hsum,interval_indicator_sum _ l h (layer_window_nodup _ _)]
  intro y hyl hyh
  rw [mem_integer_window]
  rw [hl] at hyl
  rw [hh] at hyh
  omega

private def halfLevelBounds (a b c e u w j : Int) : Int×Int :=
  (max (-a-1) (max (u-(b+c-j)-1) (max (w-(b+e-j)-1) (-((c+e-j-u-w+1)/2)))),
   min a (min (u+(b+c-j)) (min (w+(b+e-j)) ((u+w+c+e-j-1)/2))))

private def halfLevel (a b c e u w j : Int) : Int :=
  let (l,h) := halfLevelBounds a b c e u w j
  max 0 (h-l+1)

private theorem half_row_level (b c e u w x : Int) (j : Nat) :
    j<halfRow b c e u w x ↔
      (j:Int)≤2*b+1 ∧ (j:Int)≤2*c ∧ (j:Int)≤2*e ∧
      u-(b+c-j)-1≤x ∧ x≤u+(b+c-j) ∧
      w-(b+e-j)-1≤x ∧ x≤w+(b+e-j) ∧
      |2*x+1-u-w|≤c+e-j := by
  have h : j<halfRow b c e u w x ↔
      max (-b-1) (max (u-1-c-x) (x-w-e))+(j:Int)≤
        min b (min (u-1+c-x) (x-w+e)) := by
    unfold halfRow halfRowBounds
    dsimp only
    omega
  rw [h]
  simp only [le_min_iff,abs_le,show ∀ a b c : Int, max a b+c=max (a+c) (b+c) by
    intro a b c; omega,max_le_iff]
  omega

set_option maxHeartbeats 1500000 in
private theorem half_level_exact (a b c e u w : Int) (j : Nat)
    (hj : (j:Int)≤min (2*b+1) (min (2*c) (2*e))) :
    (sumN (integerWindow (-a-1) (2*a+2).toNat)
      (fun x=>if j<halfRow b c e u w x then 1 else 0):Int)=halfLevel a b c e u w j := by
  let lo := (halfLevelBounds a b c e u w j).1
  let hi := (halfLevelBounds a b c e u w j).2
  let X := integerWindow (-a-1) (2*a+2).toNat
  have he (x : Int) (hx : x∈X) :
      j<halfRow b c e u w x ↔ lo≤x ∧ x≤hi := by
    unfold X at hx
    rw [mem_integer_window] at hx
    rw [half_row_level]
    simp only [lo,hi,halfLevelBounds,max_le_iff,le_min_iff,abs_le]
    omega
  have hsum : sumN X (fun x=>if j<halfRow b c e u w x then 1 else 0)=
      sumN X (fun x=>if lo≤x ∧ x≤hi then 1 else 0) := by
    apply Nat.le_antisymm <;> apply sumN_mono <;> intro x hx <;> simp only [he x hx,le_refl]
  change (sumN X _:Int)=max 0 (hi-lo+1)
  rw [hsum,interval_indicator_sum _ lo hi (layer_window_nodup _ _)]
  · omega
  · intro x hl hh
    rw [mem_integer_window]
    dsimp [lo,hi,halfLevelBounds] at hl hh
    omega

theorem half_octagon_levels (a b c e u w : Int) (hb : 0≤b) (hc : 0≤c) (he : 0≤e) :
    (halfOctagonMass a b c e u w:Int)=
      CoupledOctagon.runningSum (fun j=>halfLevel a b c e u w j)
        ((min (2*b+1) (min (2*c) (2*e))).toNat+1) := by
  let N := (min (2*b+1) (min (2*c) (2*e))).toNat+1
  let X := integerWindow (-a-1) (2*a+2).toNat
  let F := fun x j=>if j<halfRow b c e u w x then 1 else 0
  have hF (x : Int) : sumN (List.range N) (F x)=halfRow b c e u w x := by
    apply level_sum_range
    by_contra! h
    have h' := (half_row_level b c e u w x N).mp h
    dsimp [N] at *
    omega
  change (sumN X (halfRow b c e u w):Int)=_
  rw [←show (fun x=>sumN (List.range N) (F x))=halfRow b c e u w from funext hF,layer_sum_swap]
  apply cast_sumN_levels
  intro j hj
  exact half_level_exact a b c e u w j (by dsimp [N] at hj; omega)

private theorem half_level_cap (a b c e u w j : Int)
    (ha : 0≤a) (hb : 0≤b+c-j) (hd : 0≤b+e-j) :
    halfLevel a b c e u w j≤
      MixedOctagon.gridCap (CoupledOctagon.axialCap a b c e j) (c+e-j) (u+w) 1 := by
  let l := (halfLevelBounds a b c e u w j).1
  let h := (halfLevelBounds a b c e u w j).2
  have f (i k : Int) (hl : i≤l) (hh : h≤k) : max 0 (h-l+1)≤max 0 (k-i+1) := by omega
  have hA := f (-a-1) a (by dsimp [l,halfLevelBounds]; omega) (by dsimp [h,halfLevelBounds]; omega)
  have hB := f (u-(b+c-j)-1) (u+(b+c-j))
    (by dsimp [l,halfLevelBounds]; omega) (by dsimp [h,halfLevelBounds]; omega)
  have hC := f (w-(b+e-j)-1) (w+(b+e-j))
    (by dsimp [l,halfLevelBounds]; omega) (by dsimp [h,halfLevelBounds]; omega)
  have hD := f (-((c+e-j-u-w+1)/2)) ((u+w+c+e-j-1)/2)
    (by dsimp [l,halfLevelBounds]; omega) (by dsimp [h,halfLevelBounds]; omega)
  change max 0 (h-l+1)≤_
  unfold MixedOctagon.gridCap
  apply le_min
  · unfold CoupledOctagon.axialCap
    omega
  · unfold CoupledOctagon.parityWidth
    omega

private theorem half_centre_level_exact (a b c e j : Int)
    (ha : 0≤a) (hb : 0≤b+c-j) (he : 0≤b+e-j) (hr : 0≤c+e-j) :
    halfLevel a b c e 0 0 j=
      MixedOctagon.gridCap (CoupledOctagon.axialCap a b c e j) (c+e-j) 0 1 := by
  let A := CoupledOctagon.axialCap a b c e j
  let H := min A ((c+e-j-1)/2)
  have hs : halfLevelBounds a b c e 0 0 j=(-H-1,H) := by
    apply Prod.ext
    · dsimp [halfLevelBounds,H,A,CoupledOctagon.axialCap]
      omega
    · dsimp [halfLevelBounds,H,A,CoupledOctagon.axialCap]
      omega
  rw [halfLevel,hs]
  unfold MixedOctagon.gridCap CoupledOctagon.parityWidth
  change max 0 (H-(-H-1)+1) = min (2*A+1+1) _
  dsimp [H,A,CoupledOctagon.axialCap]
  omega

/-- Mixed four-band compensation on the actual half-integral lattice. -/
theorem half_octagon_centre (a b c e u w : Int) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (he : 0≤e)
    (h : (u+w)%2=0 ∨ (c+e)%2=1 ∨ 2*a+1≤c+e) :
    halfOctagonMass a b c e u w≤halfOctagonMass a b c e 0 0 := by
  let N := (min (2*b+1) (min (2*c) (2*e))).toNat+1
  have hbound (j : Nat) (hj : j<N) : (j:Int)≤min (2*b+1) (min (2*c) (2*e)) := by
    dsimp [N] at hj
    omega
  have hist := MixedOctagon.finite_grid_levels (fun j=>CoupledOctagon.axialCap a b c e j)
    (fun j=>halfLevel a b c e u w j) (c+e) (u+w) 1 0 N (by omega) (by omega)
    (by intro j hj; have h := hbound j hj; omega)
    (by intro j hj; dsimp only [CoupledOctagon.axialCap]; omega)
    (by intro j hj; have h := hbound j hj; exact half_level_cap a b c e u w j ha (by omega) (by omega))
    (by
      rw [add_zero]
      apply MixedOctagon.grid_first_level _ _ _ _ (by omega) (by omega)
      rcases h with hp|hp|hp
      · exact Or.inl hp
      · exact Or.inr (Or.inl hp)
      · exact Or.inr (Or.inr (by dsimp only [CoupledOctagon.axialCap]; omega)))
  rw [add_zero] at hist
  have hbase := CoupledOctagon.runningSum_congr
    (fun j=>MixedOctagon.gridCap (CoupledOctagon.axialCap a b c e j) (c+e-j) 0 1)
    (fun j=>halfLevel a b c e 0 0 j) N
    (fun j hj=>by have h := hbound j hj; exact (half_centre_level_exact a b c e j ha (by omega) (by omega) (by omega)).symm)
  rw [hbase] at hist
  have hL := half_octagon_levels a b c e u w hb hc he
  have hR := half_octagon_levels a b c e 0 0 hb hc he
  change _ ≤ CoupledOctagon.runningSum (fun j=>halfLevel a b c e 0 0 j) N at hist
  change (_:Int)=CoupledOctagon.runningSum (fun j=>halfLevel a b c e u w j) N at hL
  change (_:Int)=CoupledOctagon.runningSum (fun j=>halfLevel a b c e 0 0 j) N at hR
  omega

private theorem half_octagon_swap (a b c e u w : Int) :
    halfOctagonMass a b c e u w=halfOctagonMass b a c e u (-w) := by
  rw [half_octagon_actual,half_octagon_actual]
  unfold gridMass
  rw [layer_sum_swap]
  apply congrArg (sumN _)
  funext x
  apply congrArg (sumN _)
  funext y
  have h : diagonalBands c e (u-1) w y x ↔ diagonalBands c e (u-1) (-w) x y := by
    unfold diagonalBands
    simp only [abs_le]
    omega
  by_cases hp : diagonalBands c e (u-1) w y x
  · rw [if_pos hp,if_pos (h.mp hp)]
  · rw [if_neg hp,if_neg (fun hh=>hp (h.mpr hh))]

private theorem half_octagon_shift (a b c e cx cy u w : Int) :
    gridMass (integerWindow (cx-a-1) (2*a+2).toNat)
      (integerWindow (cy-b-1) (2*b+2).toNat) (diagonalBands c e (u-1) w) =
    halfOctagonMass a b c e (u-cx-cy) (w-cx+cy) := by
  rw [half_octagon_actual]
  unfold gridMass integerWindow
  simp only [sumN_map]
  apply congrArg (sumN _)
  funext i
  apply congrArg (sumN _)
  funext j
  have h : diagonalBands c e (u-1) w (cx-a-1+(i:Int)) (cy-b-1+(j:Int)) ↔
      diagonalBands c e (u-cx-cy-1) (w-cx+cy) (-a-1+(i:Int)) (-b-1+(j:Int)) := by
    unfold diagonalBands
    simp only [abs_le]
    omega
  by_cases hp : diagonalBands c e (u-1) w (cx-a-1+(i:Int)) (cy-b-1+(j:Int))
  · rw [if_pos hp,if_pos (h.mp hp)]
  · rw [if_neg hp,if_neg (fun hh=>hp (h.mpr hh))]

theorem shifted_half_octagon_centre (a b c e cx cy u w : Int)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (he : 0≤e)
    (h : (u+w)%2=0 ∨ 2*a+1≤c+e ∨ 2*b+1≤c+e) :
    gridMass (integerWindow (cx-a-1) (2*a+2).toNat)
      (integerWindow (cy-b-1) (2*b+2).toNat) (diagonalBands c e (u-1) w) ≤
      halfOctagonMass a b c e 0 0 := by
  rw [half_octagon_shift]
  rcases h with hp|hp|hp
  · exact half_octagon_centre _ _ _ _ _ _ ha hb hc he (Or.inl (by omega))
  · exact half_octagon_centre _ _ _ _ _ _ ha hb hc he (Or.inr (Or.inr hp))
  · rw [half_octagon_swap,half_octagon_swap a b c e 0 0,neg_zero]
    exact half_octagon_centre _ _ _ _ _ _ hb ha hc he (Or.inr (Or.inr hp))

#print axioms half_octagon_actual
#print axioms half_octagon_levels
#print axioms half_octagon_centre
#print axioms shifted_half_octagon_centre

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

private def mixedOctagonCenters (x y p₀ p₁ q₀ q₁ : Int) (i : Fin 5) : Int :=
  if i=0 then 0 else if i=1 then 2*(x+y+1-p₀) else if i=2 then 2*(p₁-x-y-1)
  else if i=3 then 2*(x-y-q₀) else 2*(q₁-x+y)

private def mixedOctagonRadii (a : Nat) (h₀ h₁ h₂ h₃ l : Int) (i : Fin 5) : Int :=
  if i=0 then 2*(a:Int)+1 else if i=1 then 4*h₀+2*l else if i=2 then 4*h₁+2*l
  else if i=3 then 4*h₂+2*(1-l) else 4*h₃+2*(1-l)

/-- x and y index the geometric half-integer coordinates. -/
def mixedOctagonLength (a : Nat) (h₀ h₁ h₂ h₃ l x y p₀ p₁ q₀ q₁ : Int) : Nat :=
    fiveWindowLength (mixedOctagonCenters x y p₀ p₁ q₀ q₁) (mixedOctagonRadii a h₀ h₁ h₂ h₃ l)

private def mixedOctagonStrips (a : Nat) (h₀ h₁ h₂ h₃ l x y p₀ p₁ q₀ q₁ : Int) (z : Nat) : Prop :=
  let J := (2*(a:Int)+1-z)/2
  let K := ((z:Int)+3)/4
  let p := x+y+1
  let q := x-y
  (z:Int)≤4*(a:Int)+2 ∧ (z:Int)≤8*h₀+4*l ∧ (z:Int)≤8*h₁+4*l ∧
  (z:Int)≤8*h₂+4*(1-l) ∧ (z:Int)≤8*h₃+4*(1-l) ∧
  |p-p₀|≤J+2*h₀+l ∧ |p-p₁|≤J+2*h₁+l ∧ |q-q₀|≤J+2*h₂+1-l ∧ |q-q₁|≤J+2*h₃+1-l ∧
  |p-(p₀+p₁)/2|≤h₀+h₁+l-K ∧ |q-(q₀+q₁)/2|≤h₂+h₃+1-l-K ∧
  |2*(x-(p₀+q₁)/2)+1|≤2*(h₀+h₃-K)+1 ∧ |2*(x-(p₁+q₀)/2)+1|≤2*(h₁+h₂-K)+1 ∧
  |2*(y-(p₀-q₀)/2)+1|≤2*(h₀+h₂-K)+1 ∧ |2*(y-(p₁-q₁)/2)+1|≤2*(h₁+h₃-K)+1

set_option maxHeartbeats 1500000 in
theorem mixed_octagon_length_level (a : Nat) (h₀ h₁ h₂ h₃ l x y p₀ p₁ q₀ q₁ : Int)
    (z : Nat) (hz : 0<z) (hp : p₁%2=p₀%2) (hq : q₀%2=p₀%2) (hr : q₁%2=p₀%2) :
    z≤mixedOctagonLength a h₀ h₁ h₂ h₃ l x y p₀ p₁ q₀ q₁ ↔
      mixedOctagonStrips a h₀ h₁ h₂ h₃ l x y p₀ p₁ q₀ q₁ z := by
  unfold mixedOctagonLength mixedOctagonStrips
  dsimp only
  rw [five_window_level _ _ z hz]
  constructor
  · intro h
    have h00 := h 0 0
    have h11 := h 1 1
    have h22 := h 2 2
    have h33 := h 3 3
    have h44 := h 4 4
    have h01 := h 0 1
    have h02 := h 0 2
    have h03 := h 0 3
    have h04 := h 0 4
    have h12 := h 1 2
    have h34 := h 3 4
    have h14 := h 1 4
    have h23 := h 2 3
    have h13 := h 1 3
    have h24 := h 2 4
    simp [mixedOctagonCenters,mixedOctagonRadii,abs_le] at h00 h11 h22 h33 h44 h01 h02 h03 h04 h12 h34 h14 h23 h13 h24
    simp only [abs_le]
    exact ⟨by omega,by omega,by omega,by omega,by omega,
      ⟨by omega,by omega⟩,⟨by omega,by omega⟩,⟨by omega,by omega⟩,⟨by omega,by omega⟩,
      ⟨by omega,by omega⟩,⟨by omega,by omega⟩,⟨by omega,by omega⟩,⟨by omega,by omega⟩,
      ⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩
  · simp only [abs_le]
    rintro ⟨h00,h11,h22,h33,h44,h01,h02,h03,h04,h12,h34,h14,h23,h13,h24⟩ i j
    rcases finFive i with rfl|rfl|rfl|rfl|rfl <;>
      rcases finFive j with rfl|rfl|rfl|rfl|rfl <;>
      simp [mixedOctagonCenters,mixedOctagonRadii,abs_le] <;> omega

private def CoupledRadii.mixedDiag (g : CoupledRadii) (l : Int) (direction : Bool) (x : Option Bool) : Int :=
  g.diagonal direction x+(if direction then 1-l else l)

/-- The half-integer axial width has the extra unit. It is paid by the
complementary parity bits on the two diagonal directions. -/
theorem mixed_radius_compensation (g : CoupledRadii) (a b p₀ p₁ q₀ q₁ l : Int)
    (p q : Option Bool) (hJK : 0≤g.floorOffset+g.ceilOffset)
    (h₀ : p₀%2=q₀%2) (h₁ : p₀%2=q₁%2)
    (h₂ : p₁%2=q₀%2) (h₃ : p₁%2=q₁%2) :
    (CoupledRadii.diagonalCentre p₀ p₁ q₀ q₁ false p+
        CoupledRadii.diagonalCentre p₀ p₁ q₀ q₁ true q)%2=0 ∨
      2*g.xCap a+1≤g.mixedDiag l false p+g.mixedDiag l true q ∨
      2*g.yCap b+1≤g.mixedDiag l false p+g.mixedDiag l true q := by
  have h := coupled_radius_compensation g a b p₀ p₁ q₀ q₁ p q hJK h₀ h₁ h₂ h₃
  simp only [CoupledRadii.mixedDiag,if_true,if_false,Bool.false_eq_true]
  rcases h with hp|hp|hp
  · exact Or.inl hp
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (by omega))

#print axioms mixed_octagon_length_level
#print axioms mixed_radius_compensation

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

private def halfBandWindow (a c : Int) : List Int := integerWindow (c-a-1) (2*a+2).toNat

private theorem mem_half_band_window (a c x : Int) :
    x∈halfBandWindow a c ↔ |2*(x-c)+1|≤2*a+1 := by
  unfold halfBandWindow
  rw [mem_integer_window,abs_le]
  omega

private def mixedCap (g : CoupledRadii) (l : Int) (d : Bool) : Int :=
  min (g.mixedDiag l d none) (min (g.mixedDiag l d (some false)) (g.mixedDiag l d (some true)))

private instance (a : Nat) (h₀ h₁ h₂ h₃ l p₀ p₁ q₀ q₁ : Int) (z : Nat) :
    DecidableRel (fun x y=>mixedOctagonStrips a h₀ h₁ h₂ h₃ l x y p₀ p₁ q₀ q₁ z) := by
  intro x y
  unfold mixedOctagonStrips
  dsimp only
  infer_instance

private theorem mixed_strips_to_bands (a z : Nat) (h₀ h₁ h₂ h₃ l A B x y p₀ p₁ q₀ q₁ : Int)
    (hx : |2*x+1|≤2*A+1) (hy : |2*y+1|≤2*B+1)
    (h : mixedOctagonStrips a h₀ h₁ h₂ h₃ l x y p₀ p₁ q₀ q₁ z) :
    let g := thresholdRadii a z h₀ h₁ h₂ h₃
    (∀ i, |2*(x-CoupledRadii.axialCentre p₀ p₁ q₀ q₁ false i)+1|≤2*g.axial A false i+1) ∧
    (∀ i, |2*(y-CoupledRadii.axialCentre p₀ p₁ q₀ q₁ true i)+1|≤2*g.axial B true i+1) ∧
    (∀ i, |x+y+1-CoupledRadii.diagonalCentre p₀ p₁ q₀ q₁ false i|≤g.mixedDiag l false i) ∧
    (∀ i, |x-y-CoupledRadii.diagonalCentre p₀ p₁ q₀ q₁ true i|≤g.mixedDiag l true i) := by
  rcases h with ⟨_,_,_,_,_,hp₀,hp₁,hq₀,hq₁,hp,hq,hx₀,hx₁,hy₀,hy₁⟩
  dsimp only
  have hq₀' : |x-y-q₀|≤(2*(a:Int)+1-z)/2+2*h₂+(1-l) := by omega
  have hq₁' : |x-y-q₁|≤(2*(a:Int)+1-z)/2+2*h₃+(1-l) := by omega
  have hq' : |x-y-(q₀+q₁)/2|≤h₂+h₃-((z:Int)+3)/4+(1-l) := by omega
  have hp' : |x+y+1-(p₀+p₁)/2|≤h₀+h₁-((z:Int)+3)/4+l := by omega
  refine ⟨?_,?_,?_,?_⟩ <;> intro i <;> cases i with
  | none =>
    first | simpa [CoupledRadii.axial,CoupledRadii.axialCentre] using hx
          | simpa [CoupledRadii.axial,CoupledRadii.axialCentre] using hy
          | exact hp'
          | exact hq'
  | some i =>
    cases i <;>
      (first | exact hx₀ | exact hx₁ | exact hy₀ | exact hy₁ |
        exact hp₀ | exact hp₁ | exact hq₀' | exact hq₁')

private theorem mixed_centre_bands_to_strips (a z : Nat) (h₀ h₁ h₂ h₃ l A B x y : Int)
    (hw : (z:Int)≤4*(a:Int)+2 ∧ (z:Int)≤8*h₀+4*l ∧ (z:Int)≤8*h₁+4*l ∧
      (z:Int)≤8*h₂+4*(1-l) ∧ (z:Int)≤8*h₃+4*(1-l)) :
    let g := thresholdRadii a z h₀ h₁ h₂ h₃
    |2*x+1|≤2*g.xCap A+1 → |2*y+1|≤2*g.yCap B+1 →
    |x+y+1|≤mixedCap g l false → |x-y|≤mixedCap g l true →
      mixedOctagonStrips a h₀ h₁ h₂ h₃ l x y 0 0 0 0 z := by
  dsimp only
  intro hx hy hp hq
  obtain ⟨h0,h1,h2,h3,h4⟩ := hw
  let g := thresholdRadii a z h₀ h₁ h₂ h₃
  have hx₀ : |2*x+1|≤2*g.cross false true+1 := by
    change |2*x+1|≤2*g.xCap A+1 at hx
    have h := le_trans (min_le_right A _) (min_le_left (g.cross false true) (g.cross true false))
    change g.xCap A≤g.cross false true at h
    omega
  have hx₁ : |2*x+1|≤2*g.cross true false+1 := by
    change |2*x+1|≤2*g.xCap A+1 at hx
    have h := le_trans (min_le_right A _) (min_le_right (g.cross false true) (g.cross true false))
    change g.xCap A≤g.cross true false at h
    omega
  have hy₀ : |2*y+1|≤2*g.cross false false+1 := by
    change |2*y+1|≤2*g.yCap B+1 at hy
    have h := le_trans (min_le_right B _) (min_le_left (g.cross false false) (g.cross true true))
    change g.yCap B≤g.cross false false at h
    omega
  have hy₁ : |2*y+1|≤2*g.cross true true+1 := by
    change |2*y+1|≤2*g.yCap B+1 at hy
    have h := le_trans (min_le_right B _) (min_le_right (g.cross false false) (g.cross true true))
    change g.yCap B≤g.cross true true at h
    omega
  change |x+y+1|≤min _ (min _ _) at hp
  change |x-y|≤min _ (min _ _) at hq
  have ⟨hp0,hp'⟩ := le_min_iff.mp hp
  have ⟨hp1,hp2⟩ := le_min_iff.mp hp'
  have ⟨hq0,hq'⟩ := le_min_iff.mp hq
  have ⟨hq1,hq2⟩ := le_min_iff.mp hq'
  simp only [mixedOctagonStrips,zero_add,sub_zero,Int.zero_ediv]
  refine ⟨h0,h1,h2,h3,h4,hp1,hp2,?_,?_,?_,?_,hx₀,hx₁,hy₀,hy₁⟩
  all_goals
    dsimp [mixedCap,CoupledRadii.mixedDiag,CoupledRadii.diagonal,CoupledRadii.pMid,CoupledRadii.qMid,
      CoupledRadii.qAnchor,thresholdRadii] at hp0 hq0 hq1 hq2
    omega

set_option maxHeartbeats 1500000 in
theorem mixed_octagon_strips_centre (a z : Nat) (h₀ h₁ h₂ h₃ l A B p₀ p₁ q₀ q₁ : Int)
    (hp : p₁%2=p₀%2) (hq : q₀%2=p₀%2) (hr : q₁%2=p₀%2) :
    gridMass (halfBandWindow A 0) (halfBandWindow B 0)
      (fun x y=>mixedOctagonStrips a h₀ h₁ h₂ h₃ l x y p₀ p₁ q₀ q₁ z) ≤
      gridMass (halfBandWindow A 0) (halfBandWindow B 0)
        (fun x y=>mixedOctagonStrips a h₀ h₁ h₂ h₃ l x y 0 0 0 0 z) := by
  let g := thresholdRadii a z h₀ h₁ h₂ h₃
  let P := fun x y=>mixedOctagonStrips a h₀ h₁ h₂ h₃ l x y p₀ p₁ q₀ q₁ z
  by_cases hn : ∃ x∈halfBandWindow A 0, ∃ y∈halfBandWindow B 0, P x y
  · obtain ⟨x₀,hx₀,y₀,hy₀,hp₀⟩ := hn
    obtain ⟨i,hi⟩ : ∃ i, g.axial A false i=g.xCap A := pick_three _
    obtain ⟨j,hj⟩ : ∃ j, g.axial B true j=g.yCap B := pick_three _
    obtain ⟨k,hk⟩ : ∃ k, g.mixedDiag l false k=mixedCap g l false := pick_three _
    obtain ⟨v,hv⟩ : ∃ v, g.mixedDiag l true v=mixedCap g l true := pick_three _
    let cx := CoupledRadii.axialCentre p₀ p₁ q₀ q₁ false i
    let cy := CoupledRadii.axialCentre p₀ p₁ q₀ q₁ true j
    let u := CoupledRadii.diagonalCentre p₀ p₁ q₀ q₁ false k
    let w := CoupledRadii.diagonalCentre p₀ p₁ q₀ q₁ true v
    let Q := diagonalBands (mixedCap g l false) (mixedCap g l true) (u-1) w
    have hs (x y : Int) (hx : x∈halfBandWindow A 0) (hy : y∈halfBandWindow B 0) (hh : P x y) :
        x∈halfBandWindow (g.xCap A) cx ∧ y∈halfBandWindow (g.yCap B) cy ∧ Q x y := by
      obtain ⟨hxi,hyj,huk,hwv⟩ := mixed_strips_to_bands a z h₀ h₁ h₂ h₃ l A B x y p₀ p₁ q₀ q₁
        (by simpa using (mem_half_band_window _ _ _).mp hx) (by simpa using (mem_half_band_window _ _ _).mp hy) hh
      refine ⟨(mem_half_band_window _ _ _).mpr ?_,(mem_half_band_window _ _ _).mpr ?_,?_,?_⟩
      · rw [←hi]; exact hxi i
      · rw [←hj]; exact hyj j
      · change |x+y-(u-1)|≤mixedCap g l false
        rw [show x+y-(u-1)=x+y+1-u by omega,←hk]
        exact huk k
      · change |x-y-w|≤mixedCap g l true
        rw [←hv]; exact hwv v
    refine le_trans (grid_mass_mono _ _ (halfBandWindow (g.xCap A) cx) (halfBandWindow (g.yCap B) cy)
      P Q (layer_window_nodup _ _) (layer_window_nodup _ _) (fun x hx y hy=>hs x y hx hy)) ?_
    obtain ⟨ha,hb,hc,he⟩ := hs x₀ y₀ hx₀ hy₀ hp₀
    have xa := (mem_half_band_window _ _ _).mp ha
    have xb := (mem_half_band_window _ _ _).mp hb
    have ha' : 0≤g.xCap A := by have := abs_nonneg (2*(x₀-cx)+1); omega
    have hb' : 0≤g.yCap B := by have := abs_nonneg (2*(y₀-cy)+1); omega
    have hc' : 0≤mixedCap g l false := (abs_nonneg _).trans hc
    have he' : 0≤mixedCap g l true := (abs_nonneg _).trans he
    have hJ : 0≤g.floorOffset+g.ceilOffset := coupled_offsets_nonnegative a z hp₀.1
    have hcap := mixed_radius_compensation g A B p₀ p₁ q₀ q₁ l k v hJ
      hq.symm hr.symm (hp.trans hq.symm) (hp.trans hr.symm)
    rw [hk,hv] at hcap
    refine le_trans (shifted_half_octagon_centre _ _ _ _ cx cy u w ha' hb' hc' he' hcap) ?_
    rw [half_octagon_actual]
    apply grid_mass_mono _ _ _ _ _ _ (layer_window_nodup _ _) (layer_window_nodup _ _)
    intro x hx y hy hh
    have hx' : |2*x+1|≤2*g.xCap A+1 := by
      simpa using (mem_half_band_window (g.xCap A) 0 x).mp (by simpa [halfBandWindow] using hx)
    have hy' : |2*y+1|≤2*g.yCap B+1 := by
      simpa using (mem_half_band_window (g.yCap B) 0 y).mp (by simpa [halfBandWindow] using hy)
    have hxA : g.xCap A≤A := min_le_left _ _
    have hyB : g.yCap B≤B := min_le_left _ _
    refine ⟨(mem_half_band_window _ _ _).mpr (by rw [sub_zero]; omega),
      (mem_half_band_window _ _ _).mpr (by rw [sub_zero]; omega),?_⟩
    apply mixed_centre_bands_to_strips a z h₀ h₁ h₂ h₃ l A B x y
      ⟨hp₀.1,hp₀.2.1,hp₀.2.2.1,hp₀.2.2.2.1,hp₀.2.2.2.2.1⟩ hx' hy'
    · simpa [diagonalBands,sub_neg_eq_add] using hh.1
    · simpa [diagonalBands] using hh.2
  · apply grid_mass_mono _ _ _ _ _ _ (layer_window_nodup _ _) (layer_window_nodup _ _)
    intro x hx y hy hs
    exact False.elim (hn ⟨x,hx,y,hy,hs⟩)

#print axioms mixed_octagon_strips_centre

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

private def mixedCompCentre₀ (x y p : Int) : Int := x+y+1-p
private def mixedCompCentre₁ (x y p : Int) : Int := p-x-y-1
private def mixedCompCentre₂ (x y q : Int) : Int := x-y-q
private def mixedCompCentre₃ (x y q : Int) : Int := q-x+y

private def mixedOctagonRowOK (h₀ h₁ h₂ h₃ l t x y p₀ p₁ q₀ q₁ : Int) : Prop :=
  t%2=(mixedCompCentre₀ x y p₀-l+1)%2 ∧
  |t-mixedCompCentre₀ x y p₀|≤2*h₀+l-1 ∧ |t-mixedCompCentre₁ x y p₁|≤2*h₁+l-1 ∧
  |t-mixedCompCentre₂ x y q₀|≤2*h₂-l ∧ |t-mixedCompCentre₃ x y q₁|≤2*h₃-l

private instance (h₀ h₁ h₂ h₃ l t x y p₀ p₁ q₀ q₁ : Int) :
    Decidable (mixedOctagonRowOK h₀ h₁ h₂ h₃ l t x y p₀ p₁ q₀ q₁) := by
  unfold mixedOctagonRowOK
  infer_instance

set_option maxHeartbeats 1500000 in
theorem mixed_octagon_pascal_row (a : Nat) (h₀ h₁ h₂ h₃ l x y p₀ p₁ q₀ q₁ : Int)
    (hp : p₁%2=p₀%2) (hq : q₀%2=p₀%2) (hr : q₁%2=p₀%2)
    (n : Nat) (hn : a+1≤n) :
    sumN (integerWindow (-(n:Int)) (2*n+1)) (fun t=>
      if mixedOctagonRowOK h₀ h₁ h₂ h₃ l t x y p₀ p₁ q₀ q₁ then smoothBandWeight a t else 0) =
      mixedOctagonLength a h₀ h₁ h₂ h₃ l x y p₀ p₁ q₀ q₁ := by
  let c₀ := mixedCompCentre₀ x y p₀
  let c₁ := mixedCompCentre₁ x y p₁
  let c₂ := mixedCompCentre₂ x y q₀
  let c₃ := mixedCompCentre₃ x y q₁
  let lo := max (c₀-(2*h₀+l-1)) (max (c₁-(2*h₁+l-1)) (max (c₂-(2*h₂-l)) (c₃-(2*h₃-l))))
  let hi := min (c₀+(2*h₀+l-1)) (min (c₁+(2*h₁+l-1)) (min (c₂+(2*h₂-l)) (c₃+(2*h₃-l))))
  have hlo : lo%2=(c₀-l+1)%2 := by
    dsimp [lo,c₀,c₁,c₂,c₃,mixedCompCentre₀,mixedCompCentre₁,mixedCompCentre₂,mixedCompCentre₃]
    omega
  have hhi : hi%2=(c₀-l+1)%2 := by
    dsimp [hi,c₀,c₁,c₂,c₃,mixedCompCentre₀,mixedCompCentre₁,mixedCompCentre₂,mixedCompCentre₃]
    omega
  have hgood (t : Int) : t∈binomialStride lo hi ↔ mixedOctagonRowOK h₀ h₁ h₂ h₃ l t x y p₀ p₁ q₀ q₁ := by
    rw [binomial_stride_mem,hlo]
    change _ ↔ t%2=(c₀-l+1)%2 ∧ |t-c₀|≤2*h₀+l-1 ∧ |t-c₁|≤2*h₁+l-1 ∧
      |t-c₂|≤2*h₂-l ∧ |t-c₃|≤2*h₃-l
    simp only [lo,hi,max_le_iff,le_min_iff,abs_le]
    omega
  have hs : mixedOctagonLength a h₀ h₁ h₂ h₃ l x y p₀ p₁ q₀ q₁=
      sumN (binomialStride lo hi) (smoothBandWeight a) := by
    unfold mixedOctagonLength binomialStride
    rw [sumN_map]
    symm
    apply five_window_pascal a _ _ (by simp [mixedOctagonCenters]) (by simp [mixedOctagonRadii])
      lo hi (hlo.trans hhi.symm)
    · dsimp [fourClampLo,mixedOctagonCenters,mixedOctagonRadii,lo,c₀,c₁,c₂,c₃,
        mixedCompCentre₀,mixedCompCentre₁,mixedCompCentre₂,mixedCompCentre₃]
      omega
    · dsimp [fourClampHi,mixedOctagonCenters,mixedOctagonRadii,hi,c₀,c₁,c₂,c₃,
        mixedCompCentre₀,mixedCompCentre₁,mixedCompCentre₂,mixedCompCentre₃]
      omega
  rw [hs]
  apply Nat.le_antisymm
  · apply layer_sum_subset _ _ _ _ (layer_window_nodup _ _)
    intro t ht hv
    by_cases h : mixedOctagonRowOK h₀ h₁ h₂ h₃ l t x y p₀ p₁ q₀ q₁
    · exact ⟨(hgood t).mpr h,Nat.le_of_eq (if_pos h)⟩
    · exact False.elim (hv (if_neg h))
  · apply layer_sum_subset _ _ _ _ (binomial_stride_nodup _ _)
    intro t ht hv
    have he : |t|≤(n:Int) := by
      by_contra h
      apply hv
      have h₀ : ¬|t-1|≤(a:Int) := by rw [abs_le] at *; omega
      have h₁ : ¬|t|≤(a:Int) := by omega
      have h₂ : ¬|t+1|≤(a:Int) := by rw [abs_le] at *; omega
      simp [smoothBandWeight,h₀,h₁,h₂]
    have hmem : t∈integerWindow (-(n:Int)) (2*n+1) := by
      rw [mem_integer_window]
      have hh := abs_le.mp he
      omega
    exact ⟨hmem,Nat.le_of_eq (if_pos ((hgood t).mp ht)).symm⟩

#print axioms mixed_octagon_pascal_row

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

theorem mixed_octagon_length_centre (a : Nat) (h₀ h₁ h₂ h₃ l A B p₀ p₁ q₀ q₁ : Int)
    (hp : p₁%2=p₀%2) (hq : q₀%2=p₀%2) (hr : q₁%2=p₀%2) :
    sumN (halfBandWindow A 0) (fun x=>sumN (halfBandWindow B 0)
      (fun y=>mixedOctagonLength a h₀ h₁ h₂ h₃ l x y p₀ p₁ q₀ q₁)) ≤
      sumN (halfBandWindow A 0) (fun x=>sumN (halfBandWindow B 0)
        (fun y=>mixedOctagonLength a h₀ h₁ h₂ h₃ l x y 0 0 0 0)) := by
  let xs := halfBandWindow A 0
  let ys := halfBandWindow B 0
  let N := 4*a+2
  let F := fun p₀ p₁ q₀ q₁ x y=>mixedOctagonLength a h₀ h₁ h₂ h₃ l x y p₀ p₁ q₀ q₁
  have hrange (p₀ p₁ q₀ q₁ x y : Int) : F p₀ p₁ q₀ q₁ x y≤N := by
    by_contra! h
    have h' : (N+1)≤mixedOctagonLength a h₀ h₁ h₂ h₃ l x y p₀ p₁ q₀ q₁ := by exact h
    have h'' := (five_window_level _ _ (N+1) (by omega)).mp h' 0 0
    simp [mixedOctagonCenters,mixedOctagonRadii,N] at h''
    omega
  have he (p₀ p₁ q₀ q₁ : Int) (hp : p₁%2=p₀%2) (hq : q₀%2=p₀%2) (hr : q₁%2=p₀%2) :
      sumN xs (fun x=>sumN ys (fun y=>F p₀ p₁ q₀ q₁ x y)) =
        sumN (List.range N) (fun j=>gridMass xs ys
          (fun x y=>mixedOctagonStrips a h₀ h₁ h₂ h₃ l x y p₀ p₁ q₀ q₁ (j+1))) := by
    let level := fun x y j=> if j<F p₀ p₁ q₀ q₁ x y then 1 else 0
    have hxy (x y : Int) : F p₀ p₁ q₀ q₁ x y=sumN (List.range N) (level x y) :=
      (level_sum_range N _ (hrange _ _ _ _ _ _)).symm
    simp_rw [hxy,layer_sum_swap ys (List.range N), layer_sum_swap xs (List.range N)]
    apply congrArg (sumN _)
    funext j
    unfold gridMass
    apply congrArg (sumN _)
    funext x
    apply congrArg (sumN _)
    funext y
    have h' : j<F p₀ p₁ q₀ q₁ x y ↔
        mixedOctagonStrips a h₀ h₁ h₂ h₃ l x y p₀ p₁ q₀ q₁ (j+1) :=
      (show j<F p₀ p₁ q₀ q₁ x y ↔ j+1≤F p₀ p₁ q₀ q₁ x y by omega).trans
        (mixed_octagon_length_level a h₀ h₁ h₂ h₃ l x y p₀ p₁ q₀ q₁ (j+1) (by omega) hp hq hr)
    by_cases h : j<F p₀ p₁ q₀ q₁ x y
    · exact (if_pos h).trans (if_pos (h'.mp h)).symm
    · exact (if_neg h).trans (if_neg (fun hi=>h (h'.mpr hi))).symm
  change sumN xs (fun x=>sumN ys (fun y=>F p₀ p₁ q₀ q₁ x y)) ≤
    sumN xs (fun x=>sumN ys (fun y=>F 0 0 0 0 x y))
  rw [he _ _ _ _ hp hq hr,he 0 0 0 0 rfl rfl rfl]
  apply sumN_mono
  intro j hj
  exact mixed_octagon_strips_centre a (j+1) h₀ h₁ h₂ h₃ l A B p₀ p₁ q₀ q₁ hp hq hr


#print axioms mixed_octagon_length_centre

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

private theorem odd_window_split (n : Nat) (f : Int→Nat) :
    sumN (halfLayerWindow n 0) (fun t=>halfWeight n t*f t) =
      sumN (List.range (n+1)) (fun b=>oddLayerDrop n b*sumN (halfLayerWindow b 0) f) := by
  simp_rw [half_layers n,←layer_sum_mul_right,layer_sum_swap (halfLayerWindow n 0)]
  apply Nat.le_antisymm <;> apply sumN_mono <;> intro b hb
  all_goals
    have hbn : b≤n := by have := List.mem_range.mp hb; omega
    have hf (t : Int) :
        (if |2*t+1|≤2*(b:Int)+1 then oddLayerDrop n b else 0)*f t=
          oddLayerDrop n b*(if |2*t+1|≤2*(b:Int)+1 then f t else 0) := by
      by_cases h : |2*t+1|≤2*(b:Int)+1 <;> simp [h]
    simp_rw [hf,layer_sum_mul_left,half_window_cut n b hbn]
    exact le_rfl

private theorem band_window_nat (n : Nat) : bandWindow n 0=integerWindow (-(n:Int)) (2*n+1) := by
  unfold bandWindow
  congr 1 <;> omega

private theorem half_band_window_nat (n : Nat) : halfBandWindow n 0=halfLayerWindow n 0 := by
  unfold halfBandWindow halfLayerWindow
  congr 1 <;> omega

/-- Three binomial compensators on the mixed lattice of CF008. -/
def mixedThreeWeighted (m n l : Nat) (h₀ h₁ h₂ h₃ phase p₀ p₁ q₀ q₁ : Int) : Nat :=
  sumN (halfLayerWindow n 0) (fun x=>halfWeight n x*
    sumN (halfLayerWindow l 0) (fun y=>halfWeight l y*
      sumN (bandWindow m 0) (fun t=>if mixedOctagonRowOK h₀ h₁ h₂ h₃ phase t x y p₀ p₁ q₀ q₁ then evenRowWeight m t else 0)))

set_option maxHeartbeats 1500000 in
private theorem mixed_three_expansion (m n l : Nat) (h₀ h₁ h₂ h₃ phase p₀ p₁ q₀ q₁ : Int)
    (hp : p₁%2=p₀%2) (hq : q₀%2=p₀%2) (hr : q₁%2=p₀%2) :
    mixedThreeWeighted (m+1) n l h₀ h₁ h₂ h₃ phase p₀ p₁ q₀ q₁ =
      sumN (List.range (n+1)) (fun A=>oddLayerDrop n A*
        sumN (List.range (l+1)) (fun B=>oddLayerDrop l B*
          sumN (List.range (m+1)) (fun a=>evenBandDrop m a*
            sumN (halfLayerWindow A 0) (fun x=>sumN (halfLayerWindow B 0)
              (fun y=>mixedOctagonLength a h₀ h₁ h₂ h₃ phase x y p₀ p₁ q₀ q₁))))) := by
  let F := fun (x y : Int) (a : Nat)=>mixedOctagonLength a h₀ h₁ h₂ h₃ phase x y p₀ p₁ q₀ q₁
  have hrow (x y : Int) :
      sumN (bandWindow (m+1:Nat) 0) (fun t=>
        if mixedOctagonRowOK h₀ h₁ h₂ h₃ phase t x y p₀ p₁ q₀ q₁ then evenRowWeight (m+1) t else 0) =
        sumN (List.range (m+1)) (fun a=>evenBandDrop m a*F x y a) := by
    let f := fun t=>if mixedOctagonRowOK h₀ h₁ h₂ h₃ phase t x y p₀ p₁ q₀ q₁ then 1 else 0
    have hweight (t : Int) : evenRowWeight (m+1) t*f t =
        (if mixedOctagonRowOK h₀ h₁ h₂ h₃ phase t x y p₀ p₁ q₀ q₁ then evenRowWeight (m+1) t else 0) := by
      by_cases h : mixedOctagonRowOK h₀ h₁ h₂ h₃ phase t x y p₀ p₁ q₀ q₁ <;> simp [f,h]
    simp_rw [←hweight]
    rw [pascal_window_split]
    apply Nat.le_antisymm <;> apply sumN_mono <;> intro a ha
    all_goals
      have hma : a+1≤m+1 := by have := List.mem_range.mp ha; omega
      have hsmooth (t : Int) : smoothBandWeight a t*f t =
          (if mixedOctagonRowOK h₀ h₁ h₂ h₃ phase t x y p₀ p₁ q₀ q₁ then smoothBandWeight a t else 0) := by
        by_cases h : mixedOctagonRowOK h₀ h₁ h₂ h₃ phase t x y p₀ p₁ q₀ q₁ <;> simp [f,h]
      simp_rw [hsmooth,band_window_nat,mixed_octagon_pascal_row a h₀ h₁ h₂ h₃ phase x y p₀ p₁ q₀ q₁ hp hq hr (m+1) hma]
      exact le_rfl
  unfold mixedThreeWeighted
  simp_rw [hrow,odd_window_split n,odd_window_split l]
  apply congrArg (sumN _)
  funext A
  congr 1
  simp_rw [layer_sum_swap (halfLayerWindow A 0) (List.range (l+1)),layer_sum_mul_left]
  apply congrArg (sumN _)
  funext B
  congr 1
  simp_rw [layer_sum_swap (halfLayerWindow B 0) (List.range (m+1)),layer_sum_mul_left,
    layer_sum_swap (halfLayerWindow A 0) (List.range (m+1)),layer_sum_mul_left]
  rfl

theorem mixed_three_weighted_centre (m n l : Nat) (hm : 0<m) (h₀ h₁ h₂ h₃ phase p₀ p₁ q₀ q₁ : Int)
    (hp : p₁%2=p₀%2) (hq : q₀%2=p₀%2) (hr : q₁%2=p₀%2) :
    mixedThreeWeighted m n l h₀ h₁ h₂ h₃ phase p₀ p₁ q₀ q₁≤
      mixedThreeWeighted m n l h₀ h₁ h₂ h₃ phase 0 0 0 0 := by
  cases m with
  | zero => omega
  | succ m =>
    rw [mixed_three_expansion _ _ _ _ _ _ _ _ _ _ _ _ hp hq hr,
      mixed_three_expansion _ _ _ _ _ _ _ _ 0 0 0 0 rfl rfl rfl]
    apply sumN_mono
    intro A _
    apply Nat.mul_le_mul_left
    apply sumN_mono
    intro B _
    apply Nat.mul_le_mul_left
    apply sumN_mono
    intro a _
    exact Nat.mul_le_mul_left _ (by simpa only [half_band_window_nat] using mixed_octagon_length_centre a h₀ h₁ h₂ h₃ phase A B p₀ p₁ q₀ q₁ hp hq hr)

#print axioms mixed_three_weighted_centre

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

private def mixedThreeLinear (m n v : Nat) (f : Int→Int→Int→Nat) : Nat :=
  sumN (halfLayerWindow n 0) (fun x=>halfWeight n x*
    sumN (halfLayerWindow v 0) (fun y=>halfWeight v y*
      sumN (bandWindow m 0) (fun t=>evenRowWeight m t*f t x y)))

private def mixedThreeDev (j k l : Fin 4) (δ : Fin 4→Int) (t x y : Int) (i : Fin 4) : Int :=
  tetraCompSign j i*t+tetraCompSign k i*x+tetraCompSign l i*y+
    (tetraCompSign k i+tetraCompSign l i)/2-δ i

private def mixedThreeLayer (m n v : Nat) (j k l : Fin 4) (q : Fin 4→Nat)
    (δ : Fin 4→Int) (r : Fin 4→Nat) : Nat :=
  mixedThreeLinear m n v (fun t x y=>if mixedInside q (mixedThreeDev j k l δ t x y) r then 1 else 0)

private def mixedAxisPhase (q : Fin 4→Nat) (j k l u : Fin 4) : Prop :=
  (q j:Int)%2=(q u:Int)%2 ∧ (q k:Int)%2=(q l:Int)%2 ∧ (q j:Int)%2≠(q k:Int)%2

private def mixedRadiusHalf (q r : Fin 4→Nat) (i : Fin 4) : Int := (r i:Int)+(q i:Int)%2

set_option maxHeartbeats 1500000 in
private theorem mixed_three_row_equiv (j k l u : Fin 4)
    (hjk : j≠k) (hjl : j≠l) (hkl : k≠l) (hu : u≠j ∧ u≠k ∧ u≠l)
    (hcover : ∀ i : Fin 4, i=j ∨ i=k ∨ i=l ∨ i=u)
    (q r : Fin 4→Nat) (hq : mixedAxisPhase q j k l u)
    (δ : Fin 4→Int) (hδ : ∀ i, δ i%2=δ j%2) (t x y : Int) :
    mixedInside q (mixedThreeDev j k l δ t x y) r ↔
      mixedOctagonRowOK (mixedRadiusHalf q r j) (mixedRadiusHalf q r u) (mixedRadiusHalf q r k)
        (mixedRadiusHalf q r l) (1-(q j:Int)%2) t x y (δ j) (δ u) (-δ k) (δ l) := by
  have h₁ : mixedThreeDev j k l δ t x y j= -(t-mixedCompCentre₀ x y (δ j)) := by
    simp [mixedThreeDev,tetraCompSign,Ne.symm hjk,Ne.symm hjl,mixedCompCentre₀]
    omega
  have h₂ : mixedThreeDev j k l δ t x y u= t-mixedCompCentre₁ x y (δ u) := by
    simp [mixedThreeDev,tetraCompSign,Ne.symm hu.1,Ne.symm hu.2.1,Ne.symm hu.2.2,mixedCompCentre₁]
    omega
  have h₃ : mixedThreeDev j k l δ t x y k= t-mixedCompCentre₂ x y (-δ k) := by
    simp [mixedThreeDev,tetraCompSign,hjk,Ne.symm hkl,mixedCompCentre₂]
    omega
  have h₄ : mixedThreeDev j k l δ t x y l= t-mixedCompCentre₃ x y (δ l) := by
    simp [mixedThreeDev,tetraCompSign,hjl,hkl,mixedCompCentre₃]
    omega
  have he : mixedInside q (mixedThreeDev j k l δ t x y) r ↔
      mixedRowOK (q j) (r j) (mixedThreeDev j k l δ t x y j) ∧
      mixedRowOK (q u) (r u) (mixedThreeDev j k l δ t x y u) ∧
      mixedRowOK (q k) (r k) (mixedThreeDev j k l δ t x y k) ∧
      mixedRowOK (q l) (r l) (mixedThreeDev j k l δ t x y l) := by
    constructor
    · intro h
      exact ⟨h j,h u,h k,h l⟩
    · rintro ⟨hj,hu,hk,hl⟩ i
      rcases hcover i with rfl|rfl|rfl|rfl <;> assumption
  rw [he,h₁,h₂,h₃,h₄]
  obtain ⟨hj,hk,hjk⟩ := hq
  have hp₁ := hδ u
  have hp₂ := hδ k
  have hp₃ := hδ l
  unfold mixedRowOK mixedOctagonRowOK mixedRadiusHalf
  simp only [mixedCompCentre₀,mixedCompCentre₁,mixedCompCentre₂,mixedCompCentre₃,abs_neg,abs_le]
  omega

private theorem mixed_three_layer_weighted (m n v : Nat) (j k l u : Fin 4)
    (hjk : j≠k) (hjl : j≠l) (hkl : k≠l) (hu : u≠j ∧ u≠k ∧ u≠l)
    (hcover : ∀ i : Fin 4, i=j ∨ i=k ∨ i=l ∨ i=u)
    (q r : Fin 4→Nat) (hq : mixedAxisPhase q j k l u) (δ : Fin 4→Int) (hδ : ∀ i, δ i%2=δ j%2) :
    mixedThreeLayer m n v j k l q δ r=
      mixedThreeWeighted m n v (mixedRadiusHalf q r j) (mixedRadiusHalf q r u)
        (mixedRadiusHalf q r k) (mixedRadiusHalf q r l) (1-(q j:Int)%2) (δ j) (δ u) (-δ k) (δ l) := by
  unfold mixedThreeLayer mixedThreeLinear mixedThreeWeighted
  apply congrArg (sumN _)
  funext x
  congr 1
  apply congrArg (sumN _)
  funext y
  congr 1
  apply congrArg (sumN _)
  funext t
  dsimp only
  have h := mixed_three_row_equiv j k l u hjk hjl hkl hu hcover q r hq δ hδ t x y
  by_cases hh : mixedInside q (mixedThreeDev j k l δ t x y) r
  · rw [if_pos hh,if_pos (h.mp hh),Nat.mul_one]
  · rw [if_neg hh,if_neg (fun hg=>hh (h.mpr hg)),Nat.mul_zero]

theorem mixed_three_layer_centre (m n v : Nat) (hm : 0<m) (j k l u : Fin 4)
    (hjk : j≠k) (hjl : j≠l) (hkl : k≠l) (hu : u≠j ∧ u≠k ∧ u≠l)
    (hcover : ∀ i : Fin 4, i=j ∨ i=k ∨ i=l ∨ i=u)
    (q r : Fin 4→Nat) (hq : mixedAxisPhase q j k l u) (δ : Fin 4→Int) (hδ : ∀ i, δ i%2=δ j%2) :
    mixedThreeLayer m n v j k l q δ r≤mixedThreeLayer m n v j k l q 0 r := by
  rw [mixed_three_layer_weighted m n v j k l u hjk hjl hkl hu hcover q r hq δ hδ,
    mixed_three_layer_weighted m n v j k l u hjk hjl hkl hu hcover q r hq 0 (by intro i; rfl)]
  simp only [Pi.zero_apply,neg_zero]
  exact mixed_three_weighted_centre _ _ _ hm _ _ _ _ _ _ _ _ _
    (hδ u) (by have := hδ k; omega) (hδ l)

private theorem mixed_three_product_layers (m n v : Nat) (j k l : Fin 4) (q : Fin 4→Nat)
    (δ : Fin 4→Int) :
    mixedThreeLinear m n v (fun t x y=>product4 (fun i=>signedRowWeight (q i) (mixedThreeDev j k l δ t x y i))) =
      quadLayer (fun i=>q i/2) (fun r=>mixedQuadDrop q r*mixedThreeLayer m n v j k l q δ r) := by
  let Q := fun i=>q i/2
  let F := fun t x y r=>if mixedInside q (mixedThreeDev j k l δ t x y) r then 1 else 0
  have h (t x y : Int) :
      product4 (fun i=>signedRowWeight (q i) (mixedThreeDev j k l δ t x y i))=
        quadLayer Q (fun r=>mixedQuadDrop q r*F t x y r) := by
    rw [mixed_product_layers]
    apply congrArg (quadLayer Q)
    funext r
    by_cases hh : mixedInside q (mixedThreeDev j k l δ t x y) r <;> simp [F,hh]
  have commute {β : Type} (ls : List β) (w : β→Nat) (f : β→(Fin 4→Nat)→Nat) :
      sumN ls (fun x=>w x*quadLayer Q (fun r=>mixedQuadDrop q r*f x r)) =
        quadLayer Q (fun r=>mixedQuadDrop q r*sumN ls (fun x=>w x*f x r)) := by
    have he : (fun x=>w x*quadLayer Q (fun r=>mixedQuadDrop q r*f x r)) =
        fun x=>quadLayer Q (fun r=>mixedQuadDrop q r*(w x*f x r)) := by
      funext x
      rw [←quad_layer_scale]
      apply congrArg (quadLayer Q)
      funext r
      ac_rfl
    rw [he,quad_layer_exchange]
    simp_rw [layer_sum_mul_left]
  unfold mixedThreeLinear
  simp_rw [h,commute]
  rfl

#print axioms mixed_three_layer_centre

private theorem mixed_three_fibre_rows (a b c d : Cube) (w : Fin 256) (hw : tetraWords.contains w.val)
    (j k l : Fin 4) (m n v : Nat) (q : Fin 4→Nat)
    (ha : ∀ i, multiplicities a (tetraProfile w.val i)=(q i:Int))
    (hao : ∀ u : Fin 8, bit w.val u.val=0 → multiplicities a u=0)
    (hb : multiplicities b (singletonOpposite w.val j)=2*(m:Int))
    (hbo : ∀ u≠singletonOpposite w.val j, multiplicities b u=0)
    (hc : multiplicities c (singletonOpposite w.val k)=2*(n:Int)+1)
    (hco : ∀ u≠singletonOpposite w.val k, multiplicities c u=0)
    (hd : multiplicities d (singletonOpposite w.val l)=2*(v:Int)+1)
    (hdo : ∀ u≠singletonOpposite w.val l, multiplicities d u=0)
    (s : Score) (hs : ∀ i, tetraTwiceCoord w.val s i%2=0) :
    fibre (c++(d++(b++a))) s =
      mixedThreeLinear m n v (fun t x y=>product4 (fun i=>signedRowWeight (q i)
        (mixedThreeDev j k l (fun i=>tetraTwiceCoord w.val s i/2) t x y i))) := by
  let T (t : Int) := moment (compDeviation (singletonOpposite w.val j) t)
  let H (u : Fin 4) (t : Int) := moment (halfDeviation (singletonOpposite w.val u) t)
  let V (t x y : Int) := s-H k x-H l y-T t
  have hcoord (i : Fin 4) (t x y : Int) :
      tetraTwiceCoord w.val (V t x y) i =
        tetraTwiceCoord w.val s i-(2*x+1)*tetraCompSign k i-(2*y+1)*tetraCompSign l i-2*t*tetraCompSign j i := by
    dsimp [V,T,H]
    rw [tetra_twice_coord_sub,tetra_twice_coord_sub,tetra_twice_coord_sub,
      half_moment_coords w hw,half_moment_coords w hw,comp_moment_coords w hw]
    rfl
  have hrow (t x y : Int) : fibre a (V t x y) =
      product4 (fun i=>signedRowWeight (q i)
        (mixedThreeDev j k l (fun i=>tetraTwiceCoord w.val s i/2) t x y i)) := by
    have hpar (i : Fin 4) : tetraTwiceCoord w.val (V t x y) i%2=0 := by
      rw [hcoord]
      have h := hs i
      unfold tetraCompSign
      split <;> split <;> split <;> omega
    rw [signed_tetra_row_product a w hw _ ha hao _ hpar]
    congr 1
    funext i
    rw [hcoord]
    have he : (tetraTwiceCoord w.val s i-(2*x+1)*tetraCompSign k i-(2*y+1)*tetraCompSign l i-2*t*tetraCompSign j i)/2=
        -mixedThreeDev j k l (fun i=>tetraTwiceCoord w.val s i/2) t x y i := by
      have hp := hs i
      unfold mixedThreeDev tetraCompSign
      dsimp only
      split <;> split <;> split <;> omega
    rw [he,signed_row_symmetric]
  unfold mixedThreeLinear
  simp only [band_window_nat]
  rw [odd_compensator_convolution (d++(b++a)) c _ n hc hco]
  apply congrArg (sumN _)
  funext x
  change halfWeight n x*fibre (d++(b++a)) (s-H k x)=_
  rw [odd_compensator_convolution (b++a) d _ v hd hdo]
  congr 1
  apply congrArg (sumN _)
  funext y
  change halfWeight v y*fibre (b++a) (s-H k x-H l y)=_
  rw [single_compensator_convolution a b _ m hb hbo]
  congr 1
  apply congrArg (sumN _)
  funext t
  change evenRowWeight m t*fibre a (V t x y)=_
  rw [hrow]

/-- Uniform comparison for a full tetrahedron with two odd and one positive
even compensator in the mixed phase. -/
theorem mixed_three_compensator_fibre (a b c d : Cube) (w : Fin 256) (hw : tetraWords.contains w.val)
    (j k l u : Fin 4) (hjk : j≠k) (hjl : j≠l) (hkl : k≠l) (hu : u≠j ∧ u≠k ∧ u≠l)
    (hcover : ∀ i : Fin 4, i=j ∨ i=k ∨ i=l ∨ i=u) (m n v : Nat) (hm : 0<m)
    (q : Fin 4→Nat) (hq : mixedAxisPhase q j k l u)
    (ha : ∀ i, multiplicities a (tetraProfile w.val i)=(q i:Int))
    (hao : ∀ p : Fin 8, bit w.val p.val=0 → multiplicities a p=0)
    (hb : multiplicities b (singletonOpposite w.val j)=2*(m:Int))
    (hbo : ∀ p≠singletonOpposite w.val j, multiplicities b p=0)
    (hc : multiplicities c (singletonOpposite w.val k)=2*(n:Int)+1)
    (hco : ∀ p≠singletonOpposite w.val k, multiplicities c p=0)
    (hd : multiplicities d (singletonOpposite w.val l)=2*(v:Int)+1)
    (hdo : ∀ p≠singletonOpposite w.val l, multiplicities d p=0)
    (x y z : Int) :
    fibre (c++(d++(b++a))) (doubledTarget x y z)≤fibre (c++(d++(b++a))) 0 := by
  let δ := fun i=>tetraTwiceCoord w.val (doubledTarget x y z) i/2
  have hδ (i : Fin 4) : δ i%2=δ j%2 := by
    have hi := mixed_target_phase w hw x y z i
    have hj := mixed_target_phase w hw x y z j
    dsimp [δ]
    omega
  have hdst (i : Fin 4) : tetraTwiceCoord w.val (doubledTarget x y z) i%2=0 := by
    have hh := mixed_target_phase w hw x y z i
    omega
  let conv := mixed_three_fibre_rows a b c d w hw j k l m n v q ha hao hb hbo hc hco hd hdo
  rw [conv _ hdst,conv 0 (by intro i; rw [tetra_twice_coord_zero]; rfl)]
  have hh : (fun i=>tetraTwiceCoord w.val 0 i/2)=0 := by funext i; simp [tetra_twice_coord_zero]
  rw [hh,mixed_three_product_layers m n v j k l q δ,mixed_three_product_layers m n v j k l q 0]
  apply quad_layer_mono
  intro r
  exact Nat.mul_le_mul_left _ (mixed_three_layer_centre m n v hm j k l u hjk hjl hkl hu hcover q r hq δ hδ)

#print axioms mixed_three_compensator_fibre

end
end CF028

namespace CF028
open CentralFibre016 CentralFibre026
noncomputable section

private def fe127Word (other : Bool) : Nat := if other then 60 else 15
private def fe127J (other : Bool) : Fin 4 := if other then 3 else 1
private def fe127K (other : Bool) : Fin 4 := if other then 1 else 2
private def fe127L (other : Bool) : Fin 4 := if other then 2 else 3

private def fe127Base (i : Fin 4) : Fin 8 := tetraProfile 105 i
private def fe127Opp (i : Fin 4) : Fin 8 := singletonOpposite 105 i

set_option maxRecDepth 8192 in
theorem fe127_shape_certificate : ∀ other : Bool,
    let j := fe127J other
    let k := fe127K other
    let l := fe127L other
    let w := fe127Word other
    (j≠k ∧ j≠l ∧ k≠l ∧ (0:Fin 4)≠j ∧ (0:Fin 4)≠k ∧ (0:Fin 4)≠l) ∧
      (∀ i : Fin 4, i=j ∨ i=k ∨ i=l ∨ i=0) ∧
      (fe127Opp j≠fe127Opp k ∧ fe127Opp j≠fe127Opp l ∧ fe127Opp k≠fe127Opp l) ∧
      (bit 105 (fe127Opp j).val=0 ∧ bit 105 (fe127Opp k).val=0 ∧ bit 105 (fe127Opp l).val=0) ∧
      (bit w (fe127Opp j).val=0 ∧ bit w (fe127Opp k).val=1 ∧ bit w (fe127Opp l).val=1) ∧
      (bit w (fe127Base j).val=bit w (fe127Base 0).val ∧
       bit w (fe127Base k).val=bit w (fe127Base l).val ∧
       bit w (fe127Base j).val≠bit w (fe127Base k).val) ∧
      (∀ p : Fin 8, bit 127 p.val=
        if p=fe127Opp j ∨ p=fe127Opp k ∨ p=fe127Opp l then 1 else bit 105 p.val) := by
  decide

set_option maxHeartbeats 2500000 in
private theorem fe127_doubled (xs : Cube) (x y z : Int) (other : Bool)
    (hs : cfSupportMask (multiplicities xs)=127)
    (hw : parityBits (multiplicities xs)=fe127Word other) :
    fibre xs (doubledTarget x y z)≤fibre xs 0 := by
  let j := fe127J other
  let k := fe127K other
  let l := fe127L other
  let u := fe127Opp j
  let v := fe127Opp k
  let t := fe127Opp l
  obtain ⟨⟨hjk,hjl,hkl,h0j,h0k,h0l⟩,hcover,⟨huv,hut,hvt⟩,⟨hu,hv,ht⟩,⟨hwu,hwv,hwt⟩,
    ⟨hbj,hbk,hbjk⟩,hmask⟩ := fe127_shape_certificate other
  let a := xs.filter (fun p=>decide (bit 105 p.val=1))
  let row := fun q : Fin 8=>xs.filter (fun p=>decide (p=q))
  have hA (p : Fin 8) : multiplicities a p=if bit 105 p.val=1 then multiplicities xs p else 0 := by
    simpa [a] using filter_multiplicities xs (fun p=>decide (bit 105 p.val=1)) p
  have hR (p q : Fin 8) : multiplicities (row q) p=if p=q then multiplicities xs p else 0 := by
    simpa [row] using filter_multiplicities xs (fun p=>decide (p=q)) p
  have hperm : (row v++(row t++(row u++a))).Perm xs := by
    apply List.perm_iff_count.mpr
    intro p
    apply Int.ofNat_inj.mp
    rw [multiplicities_count,multiplicities_count,multiplicities_append,multiplicities_append,
      multiplicities_append,Pi.add_apply,Pi.add_apply,Pi.add_apply,hA,hR,hR,hR]
    have hu' : bit 105 u.val=0 := hu
    have hv' : bit 105 v.val=0 := hv
    have ht' : bit 105 t.val=0 := ht
    have huv' : u≠v := huv
    have hut' : u≠t := hut
    have hvt' : v≠t := hvt
    by_cases hpu : p=u
    · subst p
      simp [hu',huv',hut']
    · by_cases hpv : p=v
      · subst p
        simp [hv',hpu,hvt']
      · by_cases hpt : p=t
        · subst p
          simp [ht',hpu,hpv]
        · by_cases h1 : bit 105 p.val=1
          · simp [hpu,hpv,hpt,h1]
          · have hb := bits_range 105 p.val
            have h0 : bit 105 p.val=0 := by omega
            have hc0 := hmask p
            change bit 127 p.val=(if p=u ∨ p=v ∨ p=t then 1 else bit 105 p.val) at hc0
            simp [hpu,hpv,hpt,h0] at hc0
            have hz := zero_multiplicity_of_mask_zero xs p (hs ▸ hc0)
            simp [hpu,hpv,hpt,h1,hz]
  have hposu : 0<multiplicities xs u := by
    have h := cf_support_mask_at (multiplicities xs) u
    have h1 := hmask u
    change bit 127 u.val=(if u=u ∨ u=v ∨ u=t then 1 else bit 105 u.val) at h1
    simp at h1
    rw [hs,h1] at h
    split at h <;> omega
  let m := (multiplicities xs u/2).toNat
  let n := (multiplicities xs v/2).toNat
  let a₃ := (multiplicities xs t/2).toNat
  let q := fun i=> (multiplicities a (fe127Base i)).toNat
  have hpar (p : Fin 8) : multiplicities xs p%2=(bit (fe127Word other) p.val:Int) := by
    rw [←hw]; exact (parityBits_at _ p).symm
  have hpu : multiplicities xs u%2=0 := by rw [hpar]; exact_mod_cast hwu
  have hpv : multiplicities xs v%2=1 := by rw [hpar]; exact_mod_cast hwv
  have hpt : multiplicities xs t%2=1 := by rw [hpar]; exact_mod_cast hwt
  have hm : 0<m := by dsimp [m]; omega
  have hbu : multiplicities (row u) u=2*(m:Int) := by
    rw [hR,if_pos rfl]
    dsimp [m]
    omega
  have hcv : multiplicities (row v) v=2*(n:Int)+1 := by
    rw [hR,if_pos rfl]
    have h := multiplicities_nonneg xs v
    dsimp [n]
    omega
  have hdt : multiplicities (row t) t=2*(a₃:Int)+1 := by
    rw [hR,if_pos rfl]
    have h := multiplicities_nonneg xs t
    dsimp [a₃]
    omega
  have hAo (p : Fin 8) (hp : bit 105 p.val=0) : multiplicities a p=0 := by rw [hA,if_neg (by omega)]
  have hAq (i : Fin 4) : multiplicities a (fe127Base i)=(q i:Int) :=
    (Int.toNat_of_nonneg (multiplicities_nonneg _ _)).symm
  have hqpar (i : Fin 4) : (q i:Int)%2=(bit (fe127Word other) (fe127Base i).val:Int) := by
    have hb : bit 105 (fe127Base i).val=1 := tetraProfile_inside ⟨105,by decide⟩ (by decide) i
    rw [←hAq,hA,if_pos hb,hpar]
  have hphase : mixedAxisPhase q j k l 0 := by
    unfold mixedAxisPhase
    rw [hqpar,hqpar,hqpar,hqpar]
    exact ⟨by exact_mod_cast hbj,by exact_mod_cast hbk,by exact_mod_cast hbjk⟩
  let w : Fin 256 := ⟨105,by decide⟩
  have htW : tetraWords.contains w.val := by decide
  have hres := mixed_three_compensator_fibre a (row u) (row v) (row t) w htW j k l 0 hjk hjl hkl
    ⟨h0j,h0k,h0l⟩ hcover m n a₃ hm q hphase hAq hAo
    hbu (fun p hp=>by change p≠u at hp; rw [hR,if_neg hp])
    hcv (fun p hp=>by change p≠v at hp; rw [hR,if_neg hp])
    hdt (fun p hp=>by change p≠t at hp; rw [hR,if_neg hp]) x y z
  simpa only [fibre,signed_perm (hperm.map cubeScore)] using hres

/-- Both seven-profile representatives, at every target of half-cardinality. -/
theorem fe_seven_representatives : CF3FeSeven := by
  intro xs hs hw t ht hc
  by_cases hv : 0<fibre xs t
  · rw [half_cardinality_target xs t hc hv ht]
    rcases hw with h|h
    · exact fe127_doubled xs _ _ _ false hs h
    · exact fe127_doubled xs _ _ _ true hs h
  · omega

theorem cf3_fe : CF3FeRepresentatives :=
  cf3_fe_from_seven fe_seven_representatives

/-- CF3 for every list of binary triples. The fourth score coordinate
tracks half-cardinality, and accessibility means a nonempty central fibre. -/
theorem cf3 (A : Cube) (t : Score) (half_cardinality : t 3 = 0)
    (centre_accessible : 0 < fibre A 0) : fibre A t ≤ fibre A 0 :=
  cf3_half_cardinality_from_fe_seven fe_seven_representatives A t half_cardinality centre_accessible

#print axioms fe127_shape_certificate
#print axioms fe_seven_representatives
#print axioms cf3_fe
#print axioms cf3

end
end CF028
