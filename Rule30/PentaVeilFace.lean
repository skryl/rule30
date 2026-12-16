import Rule30.PentaVeilMask

/-! The elapsed time, in strobes and little-endian octal, spells
2 for initial data, 4 or 6 for generated data, 3 for old initial
data, and 7 for old generated data. A single rule recovers all
three dimensions directly from the date. -/
namespace Rule30.Penta.Veil
set_option Elab.async false

abbrev Key := Nat → Bool

def drop (M : Key) (k : Nat) : Key := fun i => M (k+i)
def tail (M : Key) : Key := fun i => M (i+1)

@[simp] theorem drop_zero (M : Key) : drop M 0=M := by funext i;simp [drop]
theorem drop_succ (M : Key) (k : Nat) : drop (tail M) k=drop M (k+1) := by
  funext i;rw [drop,tail,drop,show k+i+1=k+1+i by omega]
theorem drop_apply (M : Key) (k : Nat) : drop M k 0=M k := rfl

def digit (m : Nat) (M : Key) (d : Bool) :=
  if m=0 then if d=M 0 then 6 else 4 else 2

def paint (m : Nat) (M : Key) : List Bool → Nat
  | [] => 0
  | d::w => digit m M d+8*paint (m-1) (tail M) w

def paid (m : Nat) := if m=0 then 7 else 3

def face (m k : Nat) (M : Key) (w : List Bool) : Nat :=
  match k with
  | 0 => paint m M w
  | k+1 => paid m+8*face (m-1) k (tail M) w

def scan (p : Nat → Bool) (t : Nat) : Nat :=
  if h : 0<t then if p (t%8) then scan p (t/8)+1 else 0 else 0
termination_by t
decreasing_by exact Nat.div_lt_self h (by decide)

def cursor := scan (fun d => decide (d%2=1))
def width := scan (fun _ => true)
def origin := scan (fun d => decide (d=2 ∨ d=3))
def front (t : Nat) := t/8^(cursor t)%8

theorem scan_low (p : Nat → Bool) {d : Nat} (v : 0<d ∧ d<8) (t : Nat) :
    scan p (d+8*t)=if p d then scan p t+1 else 0 := by
  rw [scan,dif_pos (by omega),Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt v.2,
    Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt v.2,Nat.zero_add]

theorem fresh (m : Nat) (M : Key) (d : Bool) :
    0<digit m M d ∧ digit m M d<8 := by by_cases a : m=0 <;> by_cases b : d=M 0 <;> simp [digit,a,b]
theorem used (m : Nat) : 0<paid m ∧ paid m<8 := by unfold paid;split <;> decide

theorem parse (m k : Nat) (M : Key) (w : List Bool) (l : m≤k+w.length) :
    cursor (face m k M w)=k ∧ width (face m k M w)=k+w.length ∧
      origin (face m k M w)=m := by
  induction k generalizing m M with
  | zero =>
    induction w generalizing m M with
    | nil =>
      simp at l
      subst m
      simp [cursor,width,origin,face,paint,scan]
    | cons d w ih =>
      rw [List.length_cons] at l
      obtain ⟨_,f,h⟩ := ih (m-1) (tail M) (by omega)
      unfold width at f
      unfold origin at h
      rw [face] at f h
      rw [face,paint,cursor,width,origin,scan_low _ (fresh ..),scan_low _ (fresh ..),
        scan_low _ (fresh ..),f,h,List.length_cons]
      by_cases a : m=0 <;> by_cases b : d=M 0 <;> simp [digit,a,b] <;> omega
  | succ k ih =>
    obtain ⟨a,b,c⟩ := ih (m-1) (tail M) (by omega)
    unfold cursor at a
    unfold width at b
    unfold origin at c
    rw [face,cursor,width,origin,scan_low _ (used ..),scan_low _ (used ..),
      scan_low _ (used ..),a,b,c]
    by_cases g : m=0 <;> simp [paid,g] <;> omega

theorem small (m k : Nat) (M : Key) (w : List Bool) :
    face m k M w<8^(k+w.length) := by
  induction k generalizing m M with
  | zero =>
    induction w generalizing m M with
    | nil => simp [face,paint]
    | cons d w ih =>
      have h := ih (m-1) (tail M)
      rw [face,Nat.zero_add] at h
      rw [face,paint,Nat.zero_add,List.length_cons,Nat.pow_succ]
      have := fresh m M d
      omega
  | succ k ih =>
    have h := ih (m-1) (tail M)
    have := used m
    rw [face,show k+1+w.length=k+w.length+1 by omega,Nat.pow_succ];omega

theorem uncover (m k : Nat) (M : Key) (w : List Bool) :
    face m k M w/8^k=paint (m-k) (drop M k) w := by
  induction k generalizing m M with
  | zero => simp [face]
  | succ k ih =>
    rw [face,Nat.pow_succ,Nat.mul_comm _ 8,←Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt (used m).2,Nat.zero_add,
      ih,drop_succ,show m-1-k=m-(k+1) by omega]

theorem front_digit (m k : Nat) (M : Key) (d : Bool) (w : List Bool)
    (l : m≤k+(d::w).length) :
    front (face m k M (d::w))=digit (m-k) (drop M k) d := by
  rw [front,(parse m k _ _ l).1,uncover,paint,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (fresh ..).2]

end Rule30.Penta.Veil
