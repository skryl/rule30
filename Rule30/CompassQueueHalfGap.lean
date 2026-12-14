import Rule30.CompassQueueHalfStream
import Rule30.CompassQueueEchoRun

/-!
The same arithmetic record clock works on the original Queue with
any program header. A record advances to the first later strobe whose
blank run below ray −2 is longer. Each comparison terminates at or
before the first 1 on the old row.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Half
namespace Depth
open CTS (Program)
open Pulse (Word)
open Ring.Peak (gap level covers divides factor doubles)
open Echo (Trace Later compareAt rows)

def link (L : Trace) (t u : Nat) := Later L t t u

variable {p : Program} {L : Trace} {s : Nat}

private theorem observed (a : 0<s) (z : ∀ t, L t=(panel p).stream (s+t)) (t : Nat) :
    (panel p).touch (L t) (level (s+t)) := by
  obtain ⟨m,g⟩ := factor (show 0<s+t by omega)
  rw [z]
  have h : (panel p).touch ((panel p).stream (gap (s+t)*(2*m+1))) (level (s+t)) :=
    (panel p).tagged _ _
  rwa [←g] at h

theorem advance (a : 0<s) (z : ∀ t, L t=(panel p).stream (s+t)) (t : Nat) :
    link L t (t+gap (s+t)) := by
  have tag := observed a z
  have compare (u : Nat) :
      compareAt L t u (decide (level (s+t)<level (s+u))) :=
    Echo.order (tag t) (tag u)
  have g : 0<gap (s+t) := Nat.two_pow_pos _
  refine ⟨by omega,?_,?_⟩
  · have bigger : level (s+t)<level (s+(t+gap (s+t))) := by
      rw [←Nat.add_assoc]
      have b := doubles (show 0<s+t by omega)
      apply Nat.lt_of_not_ge
      intro le
      have small : gap (s+t+gap (s+t))≤gap (s+t) :=
        Nat.pow_le_pow_right (by decide) le
      omega
    simpa only [decide_eq_true bigger] using compare (t+gap (s+t))
  intro u lo hi
  have small : ¬level (s+t)<level (s+u) := by
    intro high
    have d := (divides (by omega : 0<s+u) _).mpr (Nat.le_of_lt high)
    have e : gap (s+t)∣u-t := by
      rw [show u-t=s+u-(s+t) by omega]
      exact Nat.dvd_sub d (covers (by omega))
    have := Nat.le_of_dvd (by omega : 0<u-t) e
    omega
  simpa only [decide_eq_false small] using compare u

theorem records (a : 0<s) (z : ∀ t, L t=(panel p).stream (s+t)) :
    Stream (link L) s := by
  intro i u
  rw [nextDate]
  have f := advance a z (date s i)
  exact ⟨fun g => Echo.Later.unique g f,by rintro rfl;exact f⟩

theorem installed (p : Program) (w : Word) :
    Stream (link (rows (data p).length ((code p).row w))) (launch 0 w) := by
  apply records (p:=p) (range ..).1
  intro t
  rw [rows,encoded]
  exact (panel p).clock (launch 0 w) t

theorem size (j : Nat) (w : Word) : gap (launch j w)=2^j := by
  rw [gap,level,launch,Nat.add_sub_cancel,←selected]

theorem one (j : Nat) (w : Word) :
    clock (launch j (true::w)) 1=launch (j+3) w := by
  rw [clock,clock,tick,size]
  exact pop j true w

theorem zero (j : Nat) (w : Word) :
    clock (launch j (false::w)) 2=launch (j+3) w := by
  have v : level (launch j (false::w)+2^j)=j+1 := by
    apply Gray.selected (m:=1+2*body w)
    rw [Nat.sub_add_cancel (by have := Nat.two_pow_pos j;omega),pause]
  have e : gap (launch j (false::w)+2^j)=2^(j+1) := by rw [gap,v]
  rw [clock,clock,clock,tick,tick,size,e,Nat.add_assoc]
  exact pop j false w

theorem seven (j n : Nat) :
    clock (launch j (tape (n+1))) 7=launch (j+12) (tape n) := by
  rw [tape,show 7=1+2+2+2 by decide,joinClock,joinClock,joinClock,one,zero,zero,zero]

def base (n : Nat) := launch 0 (tape n)

theorem suffix (n i : Nat) (a : i≤n) :
    clock (base n) (7*i)=launch (12*i) (tape (n-i)) := by
  induction i with
  | zero => simp [base,clock]
  | succ i ih =>
    rw [Nat.mul_succ,Nat.mul_succ,joinClock,ih (by omega),
      show n-i=n-(i+1)+1 by omega,seven]

theorem vacantStep (j : Nat) : tick (launch j [])=launch (j+1) [] := by
  rw [tick,size,vacant,vacant,repeated]

/-- The fourth gap after the block boundary has even level
inside a block and odd level at the end. -/
theorem fourth (j n : Nat) :
    gap (clock (launch j (tape n)) 3)=if n=0 then 2^(j+3) else 2^(j+6) := by
  cases n with
  | zero =>
    rw [tape,clock,clock,clock,clock,vacantStep,vacantStep,vacantStep,size]
    rfl
  | succ n =>
    rw [tape,show 3=1+2 by decide,joinClock,one,zero,size]
    rfl

end Depth
end Rule30.Rotor.Front.Pair.Compass.Queue.Half
