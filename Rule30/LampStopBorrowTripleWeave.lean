import Rule30.LampStopBorrowTripleExit
import Rule30.LampStopBorrowDrumEntry

/-!
Inverting the staggered serial connection on infinite input streams.
Every finite prefix of this inverse is exactly the finite route.
If its argument eventually follows the repeating drum, the inverse
also settles on a known phase of that same drum.
-/
namespace Rule30.LampStop.Borrow.Triple
open Diagonal (Digit send)
open Diagonal.Packets (readAt)
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
open Diagonal (Tape takeBack undo)
open Diagonal.Packets (inward recover)
open Drum (stage)

def cons (a : Digit) (u : Tape) : Tape
  | 0 => a
  | t+1 => u t
def rest (u : Tape) : Tape := fun t => u (t+1)
def weave : List Digit → Tape → Tape
  | [],u => u
  | d::s,u => inward (cons d (weave s u))
def pack (u : Tape) : Nat → List Digit
  | 0 => []
  | n+1 => u 0::pack (rest u) n

theorem inward_at (u : Tape) (t : Nat) :
    inward u t=takeBack (u (t+1)) (u t) := by
  rw [inward,Diagonal.Sections.drop,Nat.add_comm 1,undo]

theorem weave_zero (s : List Digit) (u : Tape) : weave s u 0=pull s (u 0) := by
  induction s with
  | nil => rfl
  | cons d s ih => rw [weave,inward_at,cons,cons,ih];rfl

theorem weave_rest (s : List Digit) (u : Tape) :
    rest (weave s u)=weave (advance (pull s (u 0)) s) (rest u) := by
  induction s with
  | nil => rfl
  | cons d s ih =>
    have e : send (pull (d::s) (u 0)) d=pull s (u 0) := by
      change send (takeBack (pull s (u 0)) d) d=_
      simp [takeBack,send,localRule,Bool.xor_assoc]
    rw [advance,e,weave,weave,←ih]
    funext t
    rw [rest,inward_at,inward_at,cons,cons]
    cases t with
    | zero => rw [cons,cons,weave_zero];rfl
    | succ t => rfl

theorem weave_prefix (s : List Digit) (u : Tape) (n : Nat) :
    pack (weave s u) n=route s (pack u n) := by
  induction n generalizing s u with
  | zero => rfl
  | succ n ih => rw [pack,weave_zero,weave_rest,ih,pack,route]

@[simp] theorem pack_length (u : Tape) (n : Nat) : (pack u n).length=n := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => rw [pack,List.length_cons,ih]

theorem pack_get (u : Tape) (n i : Nat) (l : i<(pack u n).length) :
    (pack u n)[i]=u i := by
  induction n generalizing u i with
  | zero => simp at l
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (rest u) i (by simpa using l)

def Follows (u : Tape) (r k : Nat) := ∀t,k≤t → u t=stage r t

theorem Follows.cons {u : Tape} {r k : Nat} (h : Follows u r k) (a : Digit) :
    Follows (Triple.cons a u) (r+6) (k+1) := by
  rintro (_|t) l
  · omega
  rw [Triple.cons,h _ (by omega)]
  simp only [stage];congr 1;omega

theorem Follows.inward {u : Tape} {r k : Nat} (h : Follows u r k) :
    Follows (Diagonal.Packets.inward u) (r+1) k := by
  intro t l
  rw [←Drum.turn,inward_at,inward_at,h _ l,h _ (by omega)]

theorem Follows.weave {u : Tape} {r k : Nat} (h : Follows u r k) (s : List Digit) :
    Follows (Triple.weave s u) (r+7*s.length) (k+s.length) := by
  induction s with
  | nil => exact h
  | cons d s ih =>
    rw [Triple.weave,List.length_cons,
      show r+7*(s.length+1)=r+7*s.length+6+1 by omega,
      show k+(s.length+1)=k+s.length+1 by omega]
    exact (ih.cons d).inward

end Rule30.LampStop.Borrow.Triple
