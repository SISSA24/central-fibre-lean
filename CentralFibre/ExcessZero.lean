import CentralFibre.HoleFree

/-!
# Excès zéro et maximalité centrale (entrée 19)

S énumère sans répétition des colonnes entières, xs en est une liste
avec multiplicités. Pour CF-N prendre ι = Fin (d+1) et les colonnes (p,1).
AllUnit exprime l'excès zéro sur les supports minimaux de dépendance
entière. La relation unitaire y est automatiquement primitive et de
support plein par minimalité.

Preuve discrète. La différence de deux signatures nulles fournit une
relation de parité prescrite par les multiplicités du résidu (witness).
Une paire répétée se retire directement (pair). Sinon, un circuit non
contenu dans le résidu permet d'annuler un coefficient pair extérieur
sans changer les parités (reduce). Un circuit intérieur fournit un bloc
équilibré (extractBlock). La descente donne l'absence héréditaire de
trous requise par CFNHoleFree.hereditary_hole_free_domination.
-/

namespace ExcessZero
open CFNHoleFree AbGroup2TF
set_option autoImplicit false
variable {ι : Type}
abbrev V (ι : Type) := ι → Int
instance : AbGroup2TF (V ι) where
  zero := fun _ => 0
  add a b i := a i + b i
  neg a i := -a i
  add_assoc a b c := funext fun i => Int.add_assoc _ _ _
  add_comm a b := funext fun i => Int.add_comm _ _
  zero_add a := funext fun i => Int.zero_add _
  add_neg_cancel a := funext fun i => by omega
  two_torsion_free a h := funext fun i => by
    have e : a i + a i = 0 := congrFun h i
    change a i = 0
    omega

variable [DecidableEq (V ι)]
abbrev W (ι : Type) := V ι → Int
def lin (S : List (V ι)) (w : W ι) : V ι :=
  fun i => (S.map fun a => w a * a i).sum

def OnList (U : List (V ι)) (w : W ι) := ∀ a, w a ≠ 0 → a ∈ U
def Rel (S U : List (V ι)) (w : W ι) :=
  lin S w = zero ∧ OnList U w ∧ ∃ a, w a ≠ 0
def Dep (S U : List (V ι)) := ∃ w, Rel S U w
def UnitRel (S U : List (V ι)) (w : W ι) :=
  Rel S U w ∧ ∀ a, w a = 0 ∨ w a = 1 ∨ w a = -1
/-- Each inclusion-minimal dependent subset admits a relation with
all nonzero coefficients equal to ±1. S lists distinct columns. -/
def AllUnit (S : List (V ι)) :=
  ∀ U, U ⊆ S → Dep S U →
    (∀ T, T ⊆ U → Dep S T → U ⊆ T) → ∃ w, UnitRel S U w

variable {S U xs ys : List (V ι)} {w : W ι}
omit [DecidableEq (V ι)] in
theorem combine (S : List (V ι)) (u v : W ι) (k : Int) (i : ι) :
    lin S (fun a => u a + k * v a) i = lin S u i + k * lin S v i := by
  induction S with
  | nil => simp [lin]
  | cons a S ih =>
    simp only [lin,List.map_cons,List.sum_cons] at *
    rw [ih, Int.add_mul, Int.mul_assoc, Int.mul_add k (v a * a i)]
    omega

def atom (a : V ι) : W ι := fun b => if b = a then 1 else 0
theorem single {a : V ι} (nd : S.Nodup) :
    lin S (atom a) = if a ∈ S then a else zero := by
  funext i
  induction S with
  | nil => simp [lin]; rfl
  | cons b S ih =>
    obtain ⟨hb,hd⟩ := List.nodup_cons.mp nd
    specialize ih hd
    by_cases h : b = a
    · subst b
      simp [hb] at ih
      change lin S (atom a) i = 0 at ih
      simp [lin,atom] at ih ⊢
      omega
    · simp [lin,atom,h,Ne.symm h] at *
      exact ih

omit [DecidableEq (V ι)] in
theorem subsetOn {T : List (V ι)} (h : OnList U w) (t : U ⊆ T) : OnList T w :=
  fun a ha => t (h a ha)

theorem shorter {a : V ι} (h : a ∈ U) : (U.erase a).length < U.length := by
  rw [List.length_erase_of_mem h]
  have := List.length_pos_of_mem h
  omega

theorem findUnit (hu : AllUnit S) (us : U ⊆ S) (dep : Dep S U) :
    ∃ v, UnitRel S U v := by
  induction U using WellFounded.induction (measure (List.length (α := V ι))).wf with
  | h U ih =>
    by_cases m : ∀ T, T ⊆ U → Dep S T → U ⊆ T
    · exact hu U us dep m
    obtain ⟨T,ts,⟨w,hw,ow,nw⟩,a,au,at'⟩ := Classical.byContradiction
      (p := ∃ T, T ⊆ U ∧ Dep S T ∧ ∃ a, a ∈ U ∧ a ∉ T) (by
        intro no
        apply m
        intro T sub d a ha
        exact Classical.byContradiction fun ht => no ⟨T,sub,d,a,ha,ht⟩)
    have te : T ⊆ U.erase a := by
      intro b hb
      exact (List.mem_erase_of_ne (show b ≠ a from by grind)).mpr (ts hb)
    obtain ⟨v,⟨hv,ov,nv⟩,uv⟩ := ih (U.erase a) (shorter au)
      (List.erase_subset.trans us) ⟨w,hw,subsetOn ow te,nw⟩
    exact ⟨v,⟨hv,subsetOn ov List.erase_subset,nv⟩,uv⟩

/-- Eliminate an exterior coefficient by an even multiple of a unit circuit. -/
theorem reduce (hu : AllUnit S) (us : U ⊆ S) (ne : ys ≠ [])
    (hw : lin S w = zero) (ow : OnList U w)
    (pw : ∀ a, w a % 2 = if a ∈ ys then 1 else 0) :
    ∃ v, UnitRel S ys v := by
  induction U using WellFounded.induction (measure (List.length (α := V ι))).wf generalizing w with
  | h U ih =>
    have nw : ∃ a, w a ≠ 0 := by
      obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil ys ne
      specialize pw a
      rw [if_pos ha] at pw
      exact ⟨a,by omega⟩
    obtain ⟨v,⟨hv,ov,nv⟩,uv⟩ := findUnit hu us ⟨w,hw,ow,nw⟩
    by_cases ok : OnList ys v
    · exact ⟨v,⟨hv,ok,nv⟩,uv⟩
    obtain ⟨a,ha,ay⟩ : ∃ a, v a ≠ 0 ∧ a ∉ ys := by
      exact Classical.byContradiction fun no => ok fun a h =>
        Classical.byContradiction fun nay => no ⟨a,h,nay⟩
    let k := if v a = 1 then -w a else w a
    have ke : k % 2 = 0 := by
      have p := pw a
      rw [if_neg ay] at p
      unfold k
      split <;> omega
    refine ih (U.erase a) (shorter (ov a ha)) (w := fun b => w b + k * v b)
      (List.erase_subset.trans us) ?_ ?_ ?_
    · funext i
      rw [combine,hw,hv]
      change (0 : Int) + k * 0 = 0
      simp
    · intro b hb
      have ba : b ≠ a := by
        intro e
        subst b
        rcases uv a with h|h|h <;> simp_all only [k,↓reduceIte,Int.mul_one,Int.mul_neg] <;> omega
      apply (List.mem_erase_of_ne ba).mpr
      by_cases wb : w b = 0
      · exact ov b (by intro vb; simp [wb,vb] at hb)
      · exact ow b wb
    · intro b
      specialize pw b
      rcases uv b with h|h|h <;> simp [h] <;> omega

omit [DecidableEq (V ι)] in
theorem lin0 (S : List (V ι)) : lin S (fun _ => 0) = zero := by
  funext i
  induction S with
  | nil => rfl
  | cons a S ih => simp [lin] at ih ⊢; exact ih

/-- The parity of a signed deletion depends only on the two multiplicities. -/
theorem witness (nd : S.Nodup) {d : V ι} (h : SubDiff xs ys d) (subS : xs ⊆ S) :
    ys ⊆ S ∧ ∃ w, lin S w = d ∧ OnList S w ∧
      ∀ a, w a % 2 = ((xs.count a : Int) - ys.count a) % 2 := by
  induction h with
  | nil => exact ⟨subS,fun _ => 0,lin0 S,by simp [OnList],by simp⟩
  | @keep a xs ys d h ih =>
    obtain ⟨ha,hx⟩ := List.cons_subset.mp subS
    obtain ⟨hy,w,hw,ow,pw⟩ := ih hx
    refine ⟨List.cons_subset.mpr ⟨ha,hy⟩,w,hw,ow,fun b => ?_⟩
    simp only [List.count_cons,Int.natCast_add]
    specialize pw b
    omega
  | @left a xs ys d h ih =>
    obtain ⟨ha,hx⟩ := List.cons_subset.mp subS
    obtain ⟨hy,w,hw,ow,pw⟩ := ih hx
    refine ⟨hy,fun b => w b + 1 * atom a b,?_,?_,?_⟩
    · funext i
      rw [combine,hw,single nd,if_pos ha]
      change d i + -a i + 1 * a i = d i
      omega
    · intro b hb
      by_cases e : b = a
      · exact e.symm ▸ ha
      · exact ow b (by simpa [atom,e] using hb)
    · intro b
      specialize pw b
      by_cases e : b = a <;> simp [atom,e,Ne.symm] at * <;> omega
  | @right a xs ys d h ih =>
    obtain ⟨ha,hx⟩ := List.cons_subset.mp subS
    obtain ⟨hy,w,hw,ow,pw⟩ := ih hx
    refine ⟨hy,fun b => w b + (-1) * atom a b,?_,?_,?_⟩
    · funext i
      rw [combine,hw,single nd,if_pos ha]
      change d i + a i + -1 * a i = d i
      omega
    · intro b hb
      by_cases e : b = a
      · exact e.symm ▸ ha
      · exact ow b (by simpa [atom,e] using hb)
    · intro b
      specialize pw b
      by_cases e : b = a <;> simp [atom,e,Ne.symm] at * <;> omega

theorem extractBlock (nd : S.Nodup) (ysS : ys ⊆ S) (ow : OnList ys w)
    (uw : ∀ a, w a = 0 ∨ w a = 1 ∨ w a = -1) :
    ∃ zs, SubDiff ys zs (lin S w) ∧ ((∃ a, w a ≠ 0) → zs.length < ys.length) := by
  induction ys generalizing w with
  | nil =>
    have e : w = fun _ => 0 := by
      funext a
      exact Classical.byContradiction fun h => List.not_mem_nil (ow a h)
    rw [e,lin0]
    exact ⟨[],.nil,by simp⟩
  | cons a ys ih =>
    obtain ⟨ha,hs⟩ := List.cons_subset.mp ysS
    by_cases h : w a = 0
    · have ot : OnList ys w := by
        intro b hb
        have := List.mem_cons.mp (ow b hb)
        grind
      obtain ⟨zs,hz,lt⟩ := ih hs ot uw
      exact ⟨a :: zs,.keep hz,fun n => Nat.succ_lt_succ (lt n)⟩
    let v := fun b => w b + (-w a) * atom a b
    have eq (b) : v b = if b = a then 0 else w b := by
      by_cases e : b = a <;> simp [v,atom,e] <;> omega
    have ov : OnList ys v := by
      intro b hb
      rw [eq] at hb
      split at hb
      · contradiction
      · exact (List.mem_cons.mp (ow b hb)).resolve_left (by assumption)
    have uv : ∀ b, v b = 0 ∨ v b = 1 ∨ v b = -1 := by
      intro b
      rw [eq]
      split
      · exact .inl rfl
      · exact uw b
    obtain ⟨zs,hz,_⟩ := ih hs ov uv
    refine ⟨zs,?_,fun _ => Nat.lt_succ_of_le hz.length_le⟩
    rcases uw a with e|e|e
    · contradiction
    · apply SubDiff.left
      have ev : lin S v = sub (lin S w) a := by
        funext i
        unfold v
        rw [combine,single nd,if_pos ha,e]
        change _ = lin S w i + -a i
        simp
      rwa [← ev]
    · apply SubDiff.right
      have ev : lin S v = add (lin S w) a := by
        funext i
        unfold v
        rw [combine,single nd,if_pos ha,e]
        change _ = lin S w i + a i
        simp
      rwa [← ev]

theorem pair (nd : S.Nodup) (ysS : ys ⊆ S) (dup : ¬ys.Nodup) :
    ∃ zs, SubDiff ys zs zero ∧ zs.length < ys.length := by
  induction ys with
  | nil => simp at dup
  | cons a ys ih =>
    obtain ⟨ha,hs⟩ := List.cons_subset.mp ysS
    by_cases m : a ∈ ys
    · have o : OnList ys (atom a) := by
        intro b hb
        by_cases e : b = a
        · exact e.symm ▸ m
        · simp [atom,e] at hb
      obtain ⟨zs,hz,_⟩ := extractBlock nd hs o (by intro b; unfold atom; split <;> simp)
      refine ⟨zs,.right ?_,Nat.lt_succ_of_le hz.length_le⟩
      rw [single nd, if_pos ha] at hz
      rwa [zero_add]
    · obtain ⟨zs,hz,lt⟩ := ih hs (by simpa [m] using dup)
      exact ⟨a::zs,.keep hz,Nat.succ_lt_succ lt⟩

theorem emptyDiff {s : V ι} :
    0 < signed xs s ↔ SubDiff xs [] s := by
  induction xs generalizing s with
  | nil =>
    constructor
    · intro h
      by_cases e : s = zero
      · subst s; exact .nil
      · simp [signed,e] at h
    · intro h; cases h; simp [signed]
  | cons a xs ih =>
    rw [signed, Nat.add_pos_iff_pos_or_pos, ih, ih]
    constructor
    · exact fun h => h.elim SubDiff.left SubDiff.right
    · intro h; cases h with
      | left h => exact Or.inl h
      | right h => exact Or.inr h

theorem peel (nd : S.Nodup) (hu : AllUnit S) (hx : xs ⊆ S)
    (bal : 0 < signed xs zero) (hy : SubDiff xs ys zero) (ne : ys ≠ []) :
    ∃ zs, SubDiff ys zs zero ∧ zs.length < ys.length := by
  obtain ⟨ysS,v,hv,ov,pv⟩ := witness nd hy hx
  by_cases dy : ys.Nodup
  · obtain ⟨_,u,hu0,ou,pu⟩ := witness nd (emptyDiff.mp bal) hx
    let w := fun a => u a + (-1) * v a
    have hw : lin S w = zero := by
      funext i
      unfold w
      rw [combine,hu0,hv]
      rfl
    have ow : OnList S w := by
      intro a ha
      by_cases h : u a = 0
      · exact ov a (by intro e; simp [w,h,e] at ha)
      · exact ou a h
    have pw : ∀ a, w a % 2 = if a ∈ ys then 1 else 0 := by
      intro a
      specialize pu a
      specialize pv a
      simp only [List.count_nil] at pu
      rw [dy.count] at pv
      unfold w
      split <;> rename_i h <;> simp [h] at pv <;> omega
    obtain ⟨t,⟨ht,ot,nt⟩,ut⟩ := reduce hu (List.Subset.refl S) ne hw ow pw
    obtain ⟨zs,hz,lt⟩ := extractBlock nd ysS ot ut
    rw [ht] at hz
    exact ⟨zs,hz,lt nt⟩
  · exact pair nd ysS dy

/-- Central domination for arbitrary multiplicities on an excess-zero support. -/
theorem central_maximal (nd : S.Nodup) (hu : AllUnit S) (hx : xs ⊆ S)
    (bal : 0 < signed xs zero) (s : V ι) : signed xs s ≤ signed xs zero := by
  apply hereditary_hole_free_domination
  intro ys hy
  rw [emptyDiff]
  induction ys using WellFounded.induction (measure (List.length (α := V ι))).wf with
  | h ys ih =>
    by_cases e : ys = []
    · subst ys; exact .nil
    obtain ⟨zs,hz,lt⟩ := peel nd hu hx bal hy e
    exact hz.zero_trans (ih zs lt (hy.zero_trans hz))

#print axioms central_maximal
end ExcessZero
