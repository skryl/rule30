import Rule30.CouplerTideSignal

/-! A common half-line of the two live histories. No predicate
of that information can certify future silence on the quiet
orbit. At delivery the contact cell makes the distinction exact
even against an arbitrary eastern continuation. -/
namespace Rule30.Coupler.Tide
open Rotor.Front.Pair.Compass
open Queue
open Queue.Fast (Clock Top)
open Queue.Flare
open Queue.Flare.Resend.Drain (program)
open Queue.Flare.Focus.Path (state successor live plus)
open Pulse (Word)
open CTS (initial next halted)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option Elab.async false

open Column.Heartbeat (intact incompatible)

def front (n : Nat) (empty : Bool) (t : Nat) : Int :=
  142+72*↑(date n empty)+32*↑t

def fixed (x : Row) (r : Int) :=
  ∀ y : Row,(∀ i<r,y i=x i) → intact y

variable (n : Nat) (empty b : Bool)

theorem covered (t : Nat) (l : t≤date n empty) :
    Base (run (board n empty b) t) (front n empty t)
      (37-71*↑(date n empty-t:Nat)) := by
  have h := Key.base (contact n empty b)
  rw [←Nat.add_sub_of_le l,run_add] at h
  rw [Nat.add_sub_of_le l] at h
  have v := Back.past h
  rwa [show Key.address (Focus.station (date n empty))-32*↑(date n empty-t:Nat)=
    front n empty t by unfold Key.address Focus.station gate front;omega] at v

theorem shared (t : Nat) (l : t≤date n empty) (i : Int) (u : i<front n empty t) :
    run (board n empty true) t i=run (board n empty false) t i := by
  rw [covered n empty true _ l _ u,covered n empty false _ l _ u]

theorem sameAt (i : Int) (u : i<pin n empty) :
    run (board n empty true) (date n empty) i=run (board n empty false) (date n empty) i := by
  rw [pin,Dispatch.pin,launch,Key.tap] at u
  rw [Key.extend (contact n empty true) i u,Key.extend (contact n empty false) i u]

theorem stillOpen (t : Nat) (l : t≤date n empty) :
    ¬intact (run (board n empty true) t) := by
  intro g
  have v := g (alarm n empty-t-11)
  have a : date n empty+11≤alarm n empty := by unfold alarm Dispatch.delay;omega
  rw [←run_add,←run_add,show t+(alarm n empty-t-11+11)=alarm n empty by omega,
    show t+(alarm n empty-t-11)=alarm n empty-11 by omega] at v
  exact incompatible (active n empty).1.1 v

theorem undecided (t : Nat) (l : t≤date n empty) :
    ¬fixed (run (board n empty false) t) (front n empty t) :=
  fun g => stillOpen n empty t l (g _ (shared n empty t l))

theorem crucial : ¬fixed (run (board n empty false) (date n empty)) (pin n empty) :=
  fun g => stillOpen n empty _ (Nat.le_refl _) (g _ (sameAt n empty))

theorem decides (y : Row) (h : ∀ i<pin n empty,
    y i=run (board n empty false) (date n empty) i) :
    intact y ↔ y (pin n empty)=false := by
  have d : 11∣date n empty := Nat.dvd_mul_right _ _
  have v := contact n empty false
  have h' : ∀ i<Key.tap (Focus.station (date n empty)),
      y i=run (board n empty false) (date n empty) i := by
    rwa [pin,Dispatch.pin,launch] at h
  have k := Key.preserved v h'
  have a := Dispatch.prepared k d
  have e := Key.exact (t:=0) (Key.starting a.1) k
  rw [Column.Heartbeat.exact_clock a,e,pin,Dispatch.pin,launch]
  simp [run]

theorem sealed :
    fixed (run (board n empty false) (date n empty)) (pin n empty+1) := by
  intro y h
  rw [decides n empty y (fun i u => h _ (by omega)),h _ (by omega),physical]

end Rule30.Coupler.Tide
