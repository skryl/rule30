import Rule30.TagRelaySixteenSwitchTable

/-!
Every map on the sixteen phases takes exactly sixteen slots.
A nonrepresentative uses its slot for a merge. A representative
uses its slot for a permutation after all the merges are done.
-/
namespace Rule30.TagRelay.Sixteen.Switch
open HiddenTile.Holly.Home.Four (Nibble Store digits encode encoded loaded loadAt)
open HiddenTile.Fir (view)

abbrev Table := Nibble → Nibble

/-- One source for each occupied output, found by a finite search. -/
def rep (f : Table) (i : Nibble) :=
  ((List.finRange 16).find? (fun j => f j==f i)).getD i

private theorem present (f : Table) (i : Nibble) :
    ∃ a,(List.finRange 16).find? (fun j => f j==f i)=some a := by
  cases e : (List.finRange 16).find? (fun j => f j==f i) with
  | some a => exact ⟨a,rfl⟩
  | none =>
    have l : i ∈ List.finRange 16 := (by decide +kernel : ∀ k : Nibble, k ∈ List.finRange 16) i
    exact False.elim ((List.find?_eq_none.mp e) i l (by simp))

theorem same (f : Table) (i : Nibble) : f (rep f i)=f i := by
  obtain ⟨a,h⟩ := present f i
  rw [rep,h,Option.getD_some]
  have e := List.find?_some h
  exact beq_iff_eq.mp e

theorem rep_eq (f : Table) (i j : Nibble) : rep f i=rep f j ↔ f i=f j := by
  constructor
  · intro h
    exact (same f i).symm.trans ((congrArg f h).trans (same f j))
  intro e
  obtain ⟨a,h⟩ := present f i
  rw [rep,rep,←e,h,Option.getD_some,Option.getD_some]

private def label (n : Nat) : Nibble := ⟨n%16,Nat.mod_lt _ (by decide)⟩

def collect (f : Table) : Nat → Program
  | 0 => []
  | n+1 =>
    if rep f (label n)=label n then collect f n
    else collect f n ++ slot true (label n) (rep f (label n))

def place (f : Table) : Nat → Program
  | 0 => []
  | n+1 =>
    let p := place f n
    if rep f (label n)=label n then p ++ slot false (eval p (label n)) (f (label n))
    else p

def compile (f : Table) := collect f 16 ++ place f 16

private theorem kept (f : Table) (j i : Nibble) :
    change true j (rep f j) (rep f i)=rep f i := by
  by_cases h : rep f i=j
  · subst j
    rw [change,if_pos rfl]
    exact (rep_eq _ _ _).mpr (same _ _)
  simp [change,h]

theorem collected (f : Table) (i : Nibble) (n : Nat) (h : n≤16) :
    eval (collect f n) i=if i.val<n then rep f i else i := by
  induction n with
  | zero => simp [collect,eval]
  | succ n ih =>
    have a : eval (collect f (n+1)) i=
        change true (label n) (rep f (label n)) (eval (collect f n) i) := by
      rw [collect]
      split
      · rename_i e
        rw [e]
        by_cases u : eval (collect f n) i=label n <;> simp [u,change]
      rw [eval_append,on_slot]
    rw [a,ih (by omega)]
    have w : (label n).val=n := Nat.mod_eq_of_lt (by omega)
    by_cases a : i.val<n
    · rw [if_pos a,if_pos (by omega),kept]
    rw [if_neg a]
    by_cases b : i=label n
    · subst i
      rw [if_pos (by omega),change,if_pos rfl]
    have u : i.val≠n := fun e => b (Fin.ext (e.trans w.symm))
    rw [if_neg (by omega)]
    simp [change,b]

private theorem cancel (a b i : Nibble) :
    change false a b (change false a b i)=i := by
  by_cases x : i=a
  · subst i
    by_cases h : b=a <;> simp [change,h]
  by_cases y : i=b
  · subst i
    simp [change,x]
  simp [change,x,y]

theorem injective (f : Table) (n : Nat) (i j : Nibble) :
    eval (place f n) i=eval (place f n) j → i=j := by
  induction n with
  | zero => exact fun h => h
  | succ n ih =>
    rw [place]
    split
    · simp only [eval_append,on_slot]
      intro h
      apply ih
      exact (cancel _ _ _).symm.trans
        ((congrArg (change false (eval (place f n) (label n)) (f (label n))) h).trans
          (cancel _ _ _))
    exact ih

theorem placed (f : Table) (i : Nibble) (n : Nat) (r : rep f i=i)
    (h : n≤16) (l : i.val<n) : eval (place f n) i=f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [place]
    have w : (label n).val=n := Nat.mod_eq_of_lt (by omega)
    by_cases b : i=label n
    · subst i
      rw [if_pos r,eval_append,on_slot,change,if_pos rfl]
    have u : i.val≠n := fun e => b (Fin.ext (e.trans w.symm))
    have v := ih (by omega) (by omega)
    split
    · rename_i e
      have diff : f i≠f (label n) := by
        intro z
        have t := (rep_eq _ _ _).mpr z
        rw [r,e] at t
        exact b t
      have distinct : eval (place f n) i≠eval (place f n) (label n) :=
        fun z => b (injective _ _ _ _ z)
      rw [eval_append,on_slot,change,if_neg distinct,v]
      simp [diff]
    exact v

theorem correct (f : Table) (i : Nibble) : eval (compile f) i=f i := by
  rw [compile,eval_append,collected _ _ _ (by decide),if_pos i.isLt]
  have r : rep f (rep f i)=rep f i := (rep_eq _ _ _).mpr (same f i)
  exact (placed _ _ _ r (by decide) (rep f i).isLt).trans (same f i)

private theorem sizes (f : Table) (n : Nat) :
    ticks (collect f n)+ticks (place f n)=6329*n ∧
    distance (collect f n)+distance (place f n)=2640*n := by
  induction n with
  | zero => simp [collect,place,ticks,distance]
  | succ n ih =>
    have a := cost true (label n) (rep f (label n))
    have b := cost false (eval (place f n) (label n)) (f (label n))
    by_cases e : rep f (label n)=label n
    · simp only [collect,place,if_pos e,ticks_append,distance_append,b.1,b.2]
      omega
    simp only [collect,place,if_neg e,ticks_append,distance_append,a.1,a.2]
    omega

theorem geometry (f : Table) :
    ticks (compile f)=101264 ∧ distance (compile f)=42240 := by
  have e := sizes f 16
  rw [compile,ticks_append,distance_append]
  omega

/-- Apply an arbitrary phase map under a common western program.
No restrictions on cells east of the shell, before or after. -/
theorem action (f : Table) {x y : Row} {i : Nibble}
    (h : Store x (issue (compile f) y) i) :
    Store (view (run x 101264) (-42240)) y (f i) := by
  have g := execute _ h
  rw [(geometry f).1,(geometry f).2,correct] at g
  exact g

def onDigits (f : Table) : Table := fun i => encode (f (digits i))

theorem decoded (f : Table) (i : Nibble) : digits (onDigits f i)=f (digits i) := HiddenTile.Holly.Home.Four.encoded _

theorem word (f : Table) {x y : Row} {i : Nibble}
    (h : Store x (issue (compile (onDigits f)) y) (encode i)) :
    Store (view (run x 101264) (-42240)) y (encode (f i)) := by
  have g := action _ h
  rwa [onDigits,HiddenTile.Holly.Home.Four.encoded] at g

end Rule30.TagRelay.Sixteen.Switch
