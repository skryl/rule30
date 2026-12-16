import Rule30.CouplerWindowSwitch

/-! On the same two receivers the phase-nine signal may be
decisive or masked. Each intervention uses a separate copy at
tick 37. The original runs have no interventions. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
open Ancestry QueueVeto.Contact
namespace Window

def atMarker (early : Bool) :=
  if early then 0x3f173cfdee6ba else 0x10c077480a85b9

def raised (early : Bool) := lay 0 48 (atMarker early ^^^ 2^2)

theorem actual (early : Bool) :
    run (Wake.initial early) 37=lay 0 48 (atMarker early) := by
  have e : ∀ a : Bool, inspect (fun _ z => z==atMarker a) 37 11 (Wake.seed a)=true :=
    by decide +kernel
  obtain ⟨_,z,g,r⟩ := inspected (e early) 0
  rw [beq_iff_eq.mp g] at r
  exact r

theorem position (early : Bool) :
    run (Wake.initial early) 37 2=early ∧ run (Wake.initial early) 37 3=false := by
  rw [actual,show (2:Int)=0+1+↑(1:Nat) by omega,show (3:Int)=0+1+↑(2:Nat) by omega,
    upper,upper]
  cases early <;> decide

theorem change (early : Bool) (j : Int) :
    raised early j = if j=3 then true else run (Wake.initial early) 37 j := by
  rw [actual]
  by_cases e : j=3
  · rw [e,if_pos rfl,show (3:Int)=0+1+↑(2:Nat) by omega,raised,upper]
    cases early <;> decide
  rw [if_neg e,raised,lay,lay]
  split
  · rfl
  rw [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false (by omega)]
  simp

theorem prevent : Off (raised false) 0 := by
  have h : inspect sleeps 24 48 (atMarker false ^^^ 2^2)=true := by decide +kernel
  exact silent h 0

private theorem restart {x : Row} (a : Primed x 0 (11+37)) : Primed x 0 9 :=
  ⟨a.1.phase (by decide),a.2⟩

theorem persists (y : Row) (m : Matches (run (Wake.initial true) 37) y 0) :
    First y 0 2 := by
  have w := Wake.prepared true
  have a := (load w.1 (w.2.replace (by decide) (by decide +kernel))).1
  have p := a.wait (t:=37) (fun i h => (Wake.arrival39 true).2 i (by omega))
  have q := restart p
  exact (q.switch m).2.mpr (.inl (position true).1)

theorem masked : First (raised true) 0 2 := by
  apply persists
  intro j h
  rw [change,if_neg (by omega)]

end Window
end Rule30.Coupler
