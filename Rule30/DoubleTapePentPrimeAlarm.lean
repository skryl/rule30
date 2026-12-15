import Rule30.DoubleTapePentPrimeReturn
import Rule30.DoubleTapeRemoteCode
import Rule30.DoubleTapePentRewriteStream

/-!
A stationary divisibility test and overflow test at a common time.
From any exactly divisible input, changing any quotient write prevents
all later hits on the 64-cell alarm.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Prime
open Two.Feedback
set_option Elab.async false

def seed (k : Nat) (d : Bool) (xs : Word) : Row := fun j =>
  if j< -2 then make k d xs Five.Velocity.arm (j+2)
  else Pent.select (Pent.seed 4) (enter empty) j

def start (k : Nat) (d : Bool) (xs : Word) := shift (seed k d xs) (-2)
def turns (k n : Nat) := Remote.index (period k n)
def arrival (k n : Nat) := Remote.date (period k n) (turns k n)
def input (k : Nat) (d : Bool) (xs : Word) := shift (start k d xs) (Remote.site (turns k xs.length))
def encoder (k : Nat) (d : Bool) :=
  Remote.encode 46 (start k d) (fun xs => period k xs.length)
def position (k n i : Nat) := site k i+2-Remote.site (turns k n)
def changed (k : Nat) (xs : Word) (i : Nat) :=
  shift (shift (edit k (seed k true xs) i) (-2)) (Remote.site (turns k xs.length))

variable {k t : Nat} {q : Reg} {d b : Bool} {xs ys : Word} {x : Row}

theorem loaded (k : Nat) (d : Bool) (xs : Word) :
    Installed k d xs (seed k d xs) Five.Velocity.arm empty := by
  refine ⟨?_,((Pent.seed_ready 4).select (enter empty)).copy fun _ _ => if_neg (by omega)⟩
  intro i hi
  rw [shift,seed,if_pos (by omega),show i+ -2+2=i by omega]

theorem terminal_of_return (a : Down (run x t) Five.Velocity.arm) (m : Mode (run x t) (exit q)) :
    Remote.Terminal (shift x (-2)) t (Rewrite.active (exit q)) := by
  constructor
  · rw [Remote.translated];exact a
  · rw [Remote.translated];exact (Rewrite.signal m).1
  rw [Remote.translated];exact (Rewrite.signal m).2

theorem terminal (k : Nat) (d : Bool) (xs : Word) :
    Remote.Terminal (start k d xs) (period k xs.length) (Rewrite.active (exit (finish d xs empty))) :=
  terminal_of_return (loaded k d xs).send.1 (loaded k d xs).send.2

theorem encoded (k : Nat) (d : Bool) (xs : Word) : (encoder k d).row xs=input k d xs := by
  apply Remote.physical xs (terminal k d xs)
  intro j hi
  rw [start,shift,seed,if_neg (by omega),Pent.blank _ _ (by omega)]

theorem first (k : Nat) (d : Bool) (xs : Word) (t : Nat) :
    Remote.First (input k d xs) t ↔ t=arrival k xs.length ∧ finish d xs empty=empty := by
  rw [input,turns,(terminal k d xs).first (Nat.le_refl _)]
  simp [Rewrite.active,arrival,turns,exit_zero]

theorem detect (k : Nat) (d : Bool) (xs : Word) :
    Remote.alarm.eventually (input k d xs) ↔ finish d xs empty=empty := by
  rw [input,turns,(terminal k d xs).eventually (Nat.le_refl _)]
  simp [Rewrite.active,exit_zero]

theorem division_alarm (k : Nat) (xs : Word) (t : Nat) :
    Remote.First ((encoder k true).row xs) t ↔ t=arrival k xs.length ∧ 3∣val xs := by
  rw [encoded,first,divides]

theorem multiplication_alarm (k : Nat) (xs : Word) (t : Nat) :
    Remote.First ((encoder k false).row xs) t ↔ t=arrival k xs.length ∧ 3*val xs<2^xs.length := by
  rw [encoded,first,(multiply xs).2]

theorem integer (k x : Nat) :
    Remote.alarm.eventually ((encoder k true).row (bits (x.log2+1) x)) ↔ 3∣x := by
  rw [encoded,detect,divides,read_bits _ _ Nat.lt_log2_self]

theorem pin (k : Nat) (d : Bool) (ys : Word) (b : Bool) (xs : Word) :
    let w := ys++b::xs
    run (input k d w) (date k ys.length) (position k w.length ys.length)=
      digit b (finish d ys empty) := by
  dsimp only
  rw [input,start,Remote.translated,Remote.translated,shift,shift,position]
  rw [show site k ys.length+2-Remote.site (turns k (ys++b::xs).length)+
      Remote.site (turns k (ys++b::xs).length)+ -2=site k ys.length by omega]
  exact (loaded k d (ys++b::xs)).pin

theorem single_edit (k : Nat) (xs : Word) (i : Nat) (j : Int) :
    changed k xs i j≠run (input k true xs) (date k i) j ↔ j=position k xs.length i := by
  rw [input,start,Remote.translated,Remote.translated,shift,shift,changed,shift,shift,single,position]
  omega

theorem edit_terminal (k : Nat) (ys : Word) (b : Bool) (xs : Word) :
    let w := ys++b::xs
    let t := period k w.length-date k ys.length
    date k ys.length+t=period k w.length ∧ Remote.index t≤turns k w.length ∧
    Remote.Terminal (shift (edit k (seed k true w) ys.length) (-2)) t
      (Rewrite.active (exit (finish true (ys++(!b)::xs) empty))) := by
  have e := (loaded k true (ys++b::xs)).returned
  have a : date k ys.length+(period k (ys++b::xs).length-date k ys.length)=
      period k (ys++b::xs).length := by
    rw [List.length_append,List.length_cons]
    exact (room k ys.length xs.length).1
  refine ⟨a,?_,terminal_of_return e.1 e.2⟩
  dsimp only [turns,Remote.index]
  omega

theorem edited_first (k : Nat) (ys : Word) (b : Bool) (xs : Word) (t : Nat) :
    Remote.First (changed k (ys++b::xs) ys.length) t ↔
      date k ys.length+t=arrival k (ys++b::xs).length ∧ 3∣val (ys++(!b)::xs) := by
  obtain ⟨a,h,e⟩ := edit_terminal k ys b xs
  rw [changed,e.first h]
  have c : arrival k (ys++b::xs).length=date k ys.length+
      Remote.date (period k (ys++b::xs).length-date k ys.length) (turns k (ys++b::xs).length) := by
    unfold arrival Remote.date
    omega
  rw [c,Nat.add_left_cancel_iff]
  simp [Rewrite.active,exit_zero,divides]

theorem edited_detect (k : Nat) (ys : Word) (b : Bool) (xs : Word) :
    Remote.alarm.eventually (changed k (ys++b::xs) ys.length) ↔ 3∣val (ys++(!b)::xs) := by
  obtain ⟨_,h,e⟩ := edit_terminal k ys b xs
  rw [changed,e.eventually h]
  simp [Rewrite.active,exit_zero,divides]

theorem suppress (k : Nat) (h : 3∣val (ys++b::xs)) :
    Remote.alarm.eventually (input k true (ys++b::xs)) ∧
    (∀ t<date k ys.length, ¬Remote.alarm.fires (run (input k true (ys++b::xs)) t)) ∧
    ¬Remote.alarm.eventually (changed k (ys++b::xs) ys.length) := by
  rw [detect,divides,edited_detect]
  refine ⟨h,?_,exact_lost h⟩
  intro t lt f
  have a := ((terminal k true (ys++b::xs)).sound (Nat.le_refl _) f).1
  have := (edit_terminal k ys b xs).1
  unfold Remote.date at a
  omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Prime
