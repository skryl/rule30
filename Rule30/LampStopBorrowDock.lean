import Rule30.LampStopBorrowScriptLive
import Rule30.GridRevisitPhaseInfluence

/-!
A fixed stationary all-time detector for a finite serial program.
The last input pair couples the generated register to the register
detector. The continuation depends only on the scheduled date.
-/
namespace Rule30.LampStop.Borrow.Landing
open Grid.Revisit.PhaseCounter
open HiddenTile.Register (detector)
open Diagonal (Digit Tape send)
open Diagonal.Packets (readAt read_injective)

def origin (d : Nat) : Int := Dock.port d+↑d-1

def post (d : Nat) : Tape
  | 0 => (!(Dock.terminal d (Dock.port d-1)),true)
  | n+1 => readAt (Dock.terminal d) (Dock.port d-2) n

def wire (d : Nat) (w : List Digit) : Tape := fun n =>
  if l : n<w.length then w[n] else post d (n-w.length)

structure Boundary (x : Row) (d m : Nat) (b : Bool) : Prop where
  west : ∀i,i<Dock.port d → run x m i=Dock.terminal d i
  control : run x m (Dock.port d)=(!b)

variable {x : Row} {j : Int} {T d m k : Nat} {c b : Bool} {w : List Digit}
  {v : List Script.Job}

theorem Boundary.detect (a : Boundary x d m b) (p : m+k=d) (s : Nat) :
    detector.fires (run x s) ↔ s+k=Dock.date d ∧ b=true := by
  have h := a.west
  rw [show m=d-k by omega] at h
  rw [Sentry.reached (k:=k) (by omega) h,show d-k=m by omega,a.control]
  simp

theorem connect (a : ∀n,readAt x (j-1) (T+n)=post d n)
    (h : readAt x (j+1) T=(false,c)) (p : j-↑T=Dock.port d) :
    Boundary x d (T+1) c := by
  have left : readAt (run x (T+1)) (Dock.port d-2)=readAt (Dock.terminal d) (Dock.port d-2) := by
    funext n
    rw [show Dock.port d-2=j-1-↑(T+1:Nat) by omega,later,
      show T+1+n=T+(n+1) by omega,a,post]
    rw [show j-1-↑(T+1:Nat)=Dock.port d-2 by omega]
  have f : readAt x (j+1) (T+1)=(Dock.terminal d (Dock.port d-1),!c) := by
    rw [localStep,h,show readAt x (j-1) T=post d 0 from a 0,post]
    cases Dock.terminal d (Dock.port d-1) <;> cases c <;> rfl
  rw [readAt,show j+1-↑(T+1:Nat)=Dock.port d by omega,Prod.mk.injEq] at f
  refine ⟨?_,f.2⟩
  intro i l
  by_cases r : i=Dock.port d-1
  · rw [r];exact f.1
  exact read_injective left i (by omega)

theorem port (a : ∀n,readAt x (j-1) (T+n)=wire d w n)
    (h : readAt x (j+1) T=(false,c)) :
    Port (run x T) (j-T) c w := by
  constructor
  · intro i l
    rw [Nat.zero_add,show j-↑T-1=j-1-↑T by omega,later,a,wire,dif_pos l]
  rw [show j-↑T+1=j+1-↑T by omega,later,Nat.add_zero,h]

theorem deliver (a : ∀n,readAt x (j-1) (T+n)=wire d w n)
    (h : readAt x (j+1) T=(false,c)) (f : finish (false,c) w=(false,b))
    (p : j-↑(T+w.length:Nat)=Dock.port d) : Boundary x d (T+w.length+1) b := by
  have r := port a h
  apply connect (j:=j) _ _ p
  · intro i
    rw [Nat.add_assoc,a,wire,dif_neg (by omega),Nat.add_sub_cancel_left]
  have z := finish_read r.data r.live
  rw [show j-↑T+1=j+1-↑T by omega,later,f] at z
  exact z

theorem end_state (a : ∀n,readAt x (j-1) (T+n)=wire d (Script.code v) n)
    (h : readAt x (j+1) T=(false,c)) (p : j=origin d) (l : T+Script.ticks v+1=d) :
    Boundary x d d (Script.value c v) := by
  have z := deliver a h (Script.script_finish c v) (by rw [Script.size,p,origin];omega)
  rwa [Script.size,l] at z

theorem script (a : ∀n,readAt x (j-1) (T+n)=wire d (Script.code v) n)
    (h : readAt x (j+1) T=(false,c)) (p : j=origin d) (l : T+Script.ticks v+1=d)
    (s : Nat) :
    detector.fires (run x s) ↔ s=Dock.date d ∧ Script.value c v=true :=
  (end_state a h p l).detect (k:=0) rfl s

end Rule30.LampStop.Borrow.Landing
