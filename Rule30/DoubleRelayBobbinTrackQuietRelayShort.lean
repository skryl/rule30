import Rule30.DoubleRelayBobbinTrackQuietSpareSignal

/-! An alternative moving guard for gaps of length three modulo four.
The input is one site above the gate. The approaching high arrives
exactly on the left edge of its light cone. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Relay.Meet
open Spare
set_option Elab.async false

structure Short (x : Row) (a : Int) (m : Nat) (b : Bool) : Prop where
  fixed : x a=true
  data : x (a+1)=b
  blank : ∀i,a+1<i → i<a+2*↑(duration m) → x i=false
  mark : x (a+2*↑(duration m))=true

variable {x : Row} {a : Int} {m : Nat} {b : Bool}

theorem Short.gap (h : Short x a m b) (s : Nat) (i : Int)
    (l : a+↑s+1<i) (d : i+↑s<a+2*↑(duration m)) : run x s i=false := by
  induction s generalizing i with
  | zero => exact h.blank _ (by omega) (by omega)
  | succ s ih =>
    rw [run,Rule30.step,ih _ (by omega) (by omega),ih _ (by omega) (by omega),
      ih _ (by omega) (by omega)]
    rfl

theorem Short.front (h : Short x a m b) (s : Nat) (l : s<duration m) :
    run x s (a+2*↑(duration m)-↑s)=true := by
  induction s with
  | zero => simpa [run] using h.mark
  | succ s ih =>
    rw [run,Rule30.step,h.gap _ _ (by omega) (by omega),h.gap _ _ (by omega) (by omega),
      show a+2*↑(duration m)-↑(s+1:Nat)+1=a+2*↑(duration m)-↑s by omega,ih (by omega)]
    rfl

theorem Short.hold (h : Short x a m b) (s : Nat) (l : s<duration m) :
    atRay x a s 0= !Spare.phase b s ∧ atRay x a s 1=b := by
  induction s with
  | zero => simp [atRay,run,h.fixed,h.data,Spare.phase]
  | succ s ih =>
    obtain ⟨d,e⟩ := ih (by omega)
    have f (i : Int) (p : 2≤i) (q : i≤3) : atRay x a s i=false := h.gap _ _ (by omega) (by omega)
    rw [Spare.next s 0,Spare.next s 1]
    change localRule _ (atRay x a s 1) (atRay x a s 2)=_ ∧
      localRule _ (atRay x a s 2) (atRay x a s 3)=_
    rw [d,e,f _ (by decide) (by decide),f _ (by decide) (by decide)]
    have p : decide ((s+1)%2=1)= !decide (s%2=1) := by
      by_cases k : s%2=1 <;> simp [k] <;> omega
    unfold Spare.phase
    rw [p]
    cases b <;> cases decide (s%2=1) <;> decide

theorem Short.guard (h : Short x a m b) (s : Nat) (l : s<duration m) :
    (atRay x a s 0 || atRay x a s 1)=true ∧ (s%2=0 → atRay x a s 0=true) := by
  rw [(h.hold _ l).1,(h.hold _ l).2]
  constructor
  · cases b <;> simp [Spare.phase]
  intro k
  simp [Spare.phase,k]

theorem Short.result (h : Short x a m b) : atRay x a (duration m) 0=b := by
  have p : 2*m+3<duration m := by unfold duration;omega
  have w : atRay x a (2*m+3) 2=true := by
    rw [atRay,show a+↑(2*m+3:Nat)+2=a+2*↑(duration m)-↑(2*m+3:Nat) by unfold duration;omega]
    exact h.front _ p
  rw [duration,Spare.next (2*m+3),show (0:Int)+2=2 by decide,w,(h.hold _ p).1,
    Spare.phase,decide_eq_true (by omega)]
  simp [localRule]

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Relay.Meet
