import Rule30.LampStopBorrowTripleBoard
import Rule30.LampStopBorrowScriptLive

/-!
Restoring an independent future operand after a staggered computation.

Suppose the first n pairs of a staggered line have known effective
values and the next is (false,g). A strip computed solely from those
n constants and any requested command stream v delivers v to that
pair. The pair then serves as an ordinary fresh control port. The
installer never needs to know g.
-/
namespace Rule30.LampStop.Borrow.Triple
open Diagonal (Digit send)
open Diagonal.Packets (readAt)
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
open Diagonal (takeBack)

def push (a : Digit) (s : List Digit) := s.foldl send a
def pull (s : List Digit) (a : Digit) := s.foldr (fun d y => takeBack y d) a

def route (s : List Digit) : List Digit → List Digit
  | [] => []
  | u::v =>
    let a := pull s u
    a :: route (advance a s) v

theorem pull_push (s : List Digit) (u : Digit) : push (pull s u) s=u := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    have h (b : Digit) : send (takeBack b a) a=b := by
      simp [send,takeBack,localRule,Bool.xor_assoc]
    change push (send (takeBack (pull s u) a) a) s=_
    rw [h,ih]

theorem push_trim (s : List Digit) (a : Digit) : push a (trim s)=push a s := by
  induction s generalizing a with
  | nil => rfl
  | cons d s ih =>
    have e : send a (d.1,!d.1 && d.2)=send a d := by
      rcases d with ⟨b,c⟩
      cases b <;> cases c <;> rfl
    change push (send a (d.1,!d.1 && d.2)) (trim s)=push (send a d) s
    rw [e,ih]

@[simp] theorem route_length (s v : List Digit) : (route s v).length=v.length := by
  induction v generalizing s with
  | nil => rfl
  | cons u v ih => rw [route,List.length_cons,ih,List.length_cons]

theorem routed (s v : List Digit) : route (trim s) v=route s v := by
  cases v with
  | nil => rfl
  | cons u v =>
    have e : pull (trim s) u=pull s u := by
      induction s with
      | nil => rfl
      | cons d s ih =>
        change takeBack (pull (trim s) u) (d.1,!d.1 && d.2)=takeBack (pull s u) d
        rw [ih]
        rcases d with ⟨b,c⟩
        cases b <;> cases c <;> rfl
    rw [route,route,e,reduced]

theorem passing (x : Row) (j : Int) (t n : Nat) :
    readAt x (j+2*↑n-1) (t+n)=push (readAt x (j-1) t) (line x j t n) := by
  induction n generalizing j t with
  | zero => simp [line,push]
  | succ n ih =>
    rw [show j+2*↑(n+1:Nat)-1=j+2+2*↑n-1 by omega,
        show t+(n+1)=t+1+n by omega,ih,line,show j+2-1=j+1 by omega,localStep]
    rfl

variable {x : Row} {j : Int} {t n : Nat} {v s : List Digit} {g : Bool}

theorem transmit_line (h : Reads x (j-1) t (route (line x j t n) v)) :
    Reads x (j+2*↑n-1) (t+n) v := by
  induction v generalizing t with
  | nil => intro m l;simp at l
  | cons a v ih =>
    rw [route] at h
    have e : readAt x (j-1) t=pull (line x j t n) a := by simpa using h 0 (by simp)
    have p : Reads x (j-1) (t+1) (route (line x j (t+1) n) v) := by
      rw [step,e]
      intro m f
      rw [show t+1+m=t+(m+1) by omega,h _ (by simpa using f)]
      rfl
    intro m f
    cases m with
    | zero => rw [Nat.add_zero,passing,e,pull_push];rfl
    | succ m =>
      rw [show t+n+(m+1)=t+1+n+m by omega,ih p _ (by simpa using f)]
      rfl

theorem port (h : Reads x (j-1) t (route s v)) (e : trim (line x j t n)=s)
    (k : readAt x (j+2*↑n+1) (t+n)=(false,g)) :
    Port (run x (t+n)) (j+2*↑n-↑(t+n:Nat)) g v := by
  rw [←e,routed] at h
  refine ⟨?_,?_⟩
  · intro i l
    rw [Nat.zero_add,show j+2*↑n-↑(t+n:Nat)-1=j+2*↑n-1-↑(t+n:Nat) by omega,later]
    exact transmit_line h i l
  · rw [show j+2*↑n-↑(t+n:Nat)+1=j+2*↑n+1-↑(t+n:Nat) by omega,later,Nat.add_zero,k]

end Rule30.LampStop.Borrow.Triple
