import Rule30.CompassBellCrestBorrowStep

/-!
The extra D is visible directly on the binary source tape.
The index uses the two unrounded quotients only. It does not
use the current carry or inspect the outcome of a generation.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow
open Pulse (Word)

theorem consumed {p : CTS.Program} (s : CTS.Config p) (k : Nat) (b : Bool)
    (h : s.tape[k]?=some b) : (iterateSource CTS.next s k).tape.head?=some b := by
  induction k generalizing s with
  | zero => cases s with | mk f u => cases u <;> exact h
  | succ k ih =>
    rw [iterateSource]
    apply ih
    obtain ⟨f,_|⟨a,u⟩⟩ := s
    · simp at h
    change (a::u)[k+1]?=some b at h
    rw [List.getElem?_cons_succ] at h
    have l := (List.getElem?_eq_some_iff.mp h).choose
    cases a
    · exact h
    exact (List.getElem?_append_left l).trans h

def extra (b : Bool) : Word := if b then [false] else []

theorem slot (u : Slots) (v : Word) (b : Bool) (w : Word)
    (e : erase u=v++extra b) (c : w[3]?=some false) :
    (pair u++w)[18*v.length+3]?=some b := by
  induction u generalizing v w with
  | nil =>
    rw [erase,eq_comm,List.append_eq_nil_iff] at e
    rcases e with ⟨rfl,g⟩
    cases b
    · exact c
    contradiction
  | cons f u ih =>
    cases f with
    | none =>
      rw [pair,List.append_assoc]
      exact ih v _ e rfl
    | some a =>
      rw [erase] at e
      cases v with
      | nil =>
        cases b
        · contradiction
        have z : a=false := (List.cons.inj e).1
        rw [z,pair];rfl
      | cons y v =>
        rw [List.cons_append,List.cons.injEq] at e
        have size : (symbol a).length=18 := by cases a <;> decide
        rw [pair,List.append_assoc,List.append_assoc,List.length_cons,
          List.getElem?_append_right (by omega),size,show 18*(v.length+1)+3-18=18*v.length+3 by omega]
        exact ih v _ e.2 (by cases a <;> rfl)

theorem spare (m n : Nat) (e : Bool) :
    Rise.pair m (n+e.toNat)=Rise.pair m n++extra e := by
  cases e
  · simp [Rise.pair,extra]
  rw [Rise.pair,Rise.pair,List.append_assoc]
  have h : List.replicate (n+1) false=List.replicate n false++[false] := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ]
      conv => rhs;rw [List.replicate_succ,List.cons_append]
      rw [ih]
  exact congrArg (List.append (List.replicate m true)) h

def offset (a : Input) (i : Nat) := 12*3^(a.h-i)+18*(up a i+down a i)+3

theorem token (a : Input) (i : Nat) (v : Word) :
    (tape (a.h-i) (walk i a.data) v)[offset a i]?=some (carry a i) := by
  have e := counts a i
  rw [spare] at e
  have g : (copies G (3^(a.h-i))++body v)[3]?=some false := by
    have z := Nat.pow_pos (show 0<3 by decide) (n:=a.h-i)
    obtain ⟨j,w⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt z)
    rw [w,copies];rfl
  have c := slot _ _ _ _ e g
  rw [Rise.pair,List.length_append,List.length_replicate,List.length_replicate] at c
  have k : (copies C (3^(a.h-i))).length=12*3^(a.h-i) := by
    rw [Split.size,show C.length=12 from rfl,Nat.mul_comm]
  rw [tape,List.append_assoc,List.append_assoc,offset,
    List.getElem?_append_right (by omega),k,Nat.add_assoc,Nat.add_sub_cancel_left]
  exact c

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow
