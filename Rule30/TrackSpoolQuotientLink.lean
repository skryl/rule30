import Rule30.TrackSpoolQuotientProgram

/-!
Two successive divide-by-two orders. The second strip thins the first
strip, bit for bit, including zeros. A divide that would leave a
remainder instead keeps every marker. Seven control states cover the
three possible branch pairs and their within-group positions.
-/
namespace Rule30.TrackSpool.Quotient.Link

abbrev R := Fin 7

def division (n : Nat) := if n%2=0 then n/2 else n

def pay (divide carry b : Bool) := b && (!divide || carry)

def next (divide carry b : Bool) := carry ^^ (divide && b)

def sift (divide carry : Bool) : Tape → Tape
  | [] => []
  | b::w => pay divide carry b :: sift divide (next divide carry b) w

def debt (divide carry : Bool) : Tape → Bool
  | [] => carry
  | b::w => debt divide (next divide carry b) w

theorem sift_append (d c : Bool) (u v : Tape) :
    sift d c (u++v)=sift d c u ++ sift d (debt d c u) v := by
  induction u generalizing c with
  | nil => rfl
  | cons b w ih => rw [List.cons_append,sift,sift,debt,List.cons_append,ih]

theorem sift_off (c : Bool) (w : Tape) : sift false c w=w := by
  induction w generalizing c with
  | nil => rfl
  | cons b w ih => rw [sift,ih];cases b <;> rfl

def parity (c : Bool) : S := if c then 1 else 0

theorem half (c : Bool) (w : Tape) :
    (sift true c w).count true=groups 1 (parity c) w := by
  induction w generalizing c with
  | nil => rfl
  | cons b w ih =>
    rw [sift,List.count_cons,ih,groups,Nat.add_comm]
    cases b <;> cases c <;> rfl

def thin (w : Tape) := sift (decide (w.count true%2=0)) false w

theorem divided (w : Tape) : (thin w).count true=division (w.count true) := by
  unfold thin division
  split
  · rename_i h
    rw [decide_eq_true h,half]
    exact (measure (d:=1) (by decide) w).2
  · rename_i h
    rw [decide_eq_false h,sift_off]

def shift (b : Bool) (q : R) : R :=
  if b then
    match q with
    | 0 => 1
    | 1 => 2
    | 2 => 3
    | 3 => 0
    | 4 => 5
    | 5 => 4
    | 6 => 6
  else q

def left (q : R) := decide (q.val<6)
def right (q : R) := decide (q.val<4)
def first (q : R) := decide (q.val%2=1)
def second (q : R) := decide (q=2 ∨ q=3)

def mode (q : S) : R := if q=0 then 0 else if q=2 then 4 else 6
def enter (w : Tape) : R := mode (scan 3 0 w)

theorem initial (w : Tape) :
    left (enter w)=decide (w.count true%2=0) ∧
    right (enter w)=decide (division (w.count true)%2=0) ∧
    first (enter w)=false ∧ second (enter w)=false := by
  have h := (measure (d:=3) (by decide) w).1
  change (scan 3 0 w).val=w.count true%4 at h
  unfold enter mode
  by_cases a : w.count true%4=0
  · have e : scan 3 0 w=0 := Fin.ext (h.trans a)
    rw [if_pos e,decide_eq_true (by omega : w.count true%2=0),division,if_pos (by omega),
      decide_eq_true (by omega : w.count true/2%2=0)]
    decide
  have e : scan 3 0 w≠0 := by intro z;rw [z] at h;exact a h.symm
  rw [if_neg e]
  by_cases b : w.count true%4=2
  · have z : scan 3 0 w=2 := Fin.ext (h.trans b)
    rw [if_pos z,decide_eq_true (by omega : w.count true%2=0),division,if_pos (by omega),
      decide_eq_false (by omega : w.count true/2%2≠0)]
    decide
  have z : scan 3 0 w≠2 := by intro z;rw [z] at h;exact b h.symm
  rw [if_neg z,division,if_neg (by omega),decide_eq_false (by omega : w.count true%2≠0)]
  decide

end Rule30.TrackSpool.Quotient.Link
