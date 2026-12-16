import Rule30.PentaTollSwiftBoot
import Rule30.PentaTollSwiftBootSweep
import Rule30.PentaTollSwiftBootRestart

/-! The copy law on the fixed-background row. Up to the first
return from a new lamp, the requested copies are exactly the
output taps produced during finite initialization. Subsequent
copies come from ordinary western cells of the running machine. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot
open Literal (Token)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def count (w : List Token) := 3*width w-delay w

def source (w : List Token) (x : Row) (k : Nat) :=
  if k<count w then voice (trial w) (delay w+k)
  else voice x (k-count w)

def Transit (w : List Token) (x : Row) :=
  ∀k,listen k=true → run x (417222*k-344) 220=source w x k

theorem old (w : List Token) (k : Nat) (l : k<3*width w) :
    voice (trial w) k=voice (board w) k := by
  unfold voice
  apply cone (agree w)
  have r (i : Nat) : offset i≤69545 := by unfold offset;split <;> first | decide | split <;> decide
  have a := r (k%3)
  unfold time length
  omega

theorem newLamp (w : List Token) (k : Nat) :
    voice (armed w) k=voice (board w) (3*width w+k) := by
  rw [voice,voice,restart,←run_add,time,show (3*width w+k)/3=width w+k/3 by omega,
    show (3*width w+k)%3=k%3 by omega,Nat.mul_add,Nat.add_assoc]

theorem origin (w : List Token) (k : Nat) :
    source w (armed w) k=voice (board w) (delay w+k) := by
  rw [source]
  split
  · rename_i l
    exact old _ _ (by unfold count at l;omega)
  rename_i l
  rw [newLamp,show 3*width w+(k-count w)=delay w+k by unfold count width at *;omega]

theorem positive {k : Nat} (h : listen k=true) : 0<k := by
  have e := ((listens _).mp h).1
  apply Nat.lt_of_not_ge
  intro l
  have z : Nine.fixed.age 0=Nine.fixed.depth+1 := Nine.Code.unmarked [] _
  rw [Nine.Code.fromEast,show (3*k+2)/81=0 by omega,z,decide_eq_false_iff_not] at e
  omega

theorem scheduleAt (w : List Token) (k : Nat) : listen (delay w+k)=listen k := by
  have a (i : Nat) : listen (k+Nine.fixed.period/3*i)=listen k := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.mul_succ,←Nat.add_assoc,shift,ih]
  have b := Nine.fixed.aligned
  rw [show delay w+k=k+Nine.fixed.period/3*(9*w.length) by
    rw [delay,←Nat.mul_assoc _ 9,show Nine.fixed.period/3*9=3*Nine.fixed.period by omega,
      Nat.mul_assoc,Nat.add_comm],a]

theorem entrance (w : List Token) (k : Nat) (l : 0<k) :
    run (armed w) (417222*k-344) 220=
      run (board w) (417222*(Nine.fixed.period/3+(delay w+k))-344) 220 := by
  rw [restart,←run_add,time,span,cutoff]
  unfold length
  rw [show 139074*(3*(Nine.fixed.period/3+delay w))+(417222*k-344)=
    417222*(Nine.fixed.period/3+(delay w+k))-344 by omega]

theorem transfer (w : List Token) : Transit w (armed w) ↔ Returns w (board w) := by
  constructor
  · intro h k l b
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [scheduleAt] at b
    rw [←entrance _ _ (positive b),←origin]
    exact h _ b
  intro h k b
  rw [entrance _ _ (positive b),origin]
  exact h _ (by omega) (by rw [scheduleAt];exact b)

theorem readout (w : List Token) (t : Nat) :
    sparse (run (armed w)) t ↔ plate.fires (run (armed w) t) := by
  rw [restart]
  simpa only [sparse,Nat.add_assoc,run_add _ (time w)] using ((loaded w).every (time w+t)).1

end Rule30.Penta.Toll.Swift.Hold.Boot
