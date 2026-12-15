import Rule30.CompassBellCrestTempoFieldCarryRecurSignal

/-! A fixed single-column alarm for two consecutive pulses.
Of the 149218 samples spanned by the test, just 277 are read.
The probes have fixed delays and do not depend on a command clock. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur.Ear
open Rule30.HiddenTile.Oak (wave)
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

abbrev sensor := Rule30.HiddenTile.Oak.station

def shift (i : Nat) :=
  if i=1 then 1 else if i=2 then 3 else if i=3 then 5 else 0

def rowTap (i : Nat) := 53+101*i+shift i

def rowBit (i : Nat) := decide (i≠2)

def tests (f : Nat → Bool) : Prop :=
  f 0=false ∧ f 149217=false ∧
  f 60562=false ∧ f 60590=false ∧ f 60599=false ∧
  ∀i<272,f (rowTap i)=rowBit i

def hear (r : Nat → Row) (t : Nat) := tests (fun i => r (t+i) sensor)

def report (r : Nat → Row) (t : Nat) := ∃u,hear r u ∧ t=u+149217

def tone (t : Nat) := (0x15e9027ec0dfd15796a68c39e3:Nat).testBit (t%101)


theorem tail (b : Bool) (u : Nat) (l : 53≤u) : wave b u=tone u := by
  have e : ∀v : Fin 101,wave false (101+v.val)=tone v.val := by decide +kernel
  have q := e ⟨u%101,by omega⟩
  dsimp only at q
  rw [tone,Nat.mod_mod] at q
  rw [tone,←q,wave,wave,if_neg (by omega),if_neg (by omega),stock,stock]
  apply bit.same
  omega

theorem shifts (i : Nat) : shift i≤5 := by
  unfold shift
  split
  · decide
  split
  · decide
  split <;> decide

theorem extent (i : Nat) (l : i<272) : 53≤rowTap i ∧ rowTap i≤27429 := by
  have := shifts i
  unfold rowTap
  omega

theorem opposite (i : Nat) (b : Bool) : wave b (shift i)≠rowBit i := by
  unfold shift rowBit
  rcases (show i=1 ∨ i=2 ∨ i=3 ∨ (i≠1 ∧ i≠2 ∧ i≠3) by omega) with rfl|rfl|rfl|⟨a,d,c⟩
  all_goals try rw [if_neg a,if_neg d,if_neg c,decide_eq_true d]
  all_goals cases b <;> decide

theorem needed (i : Nat) : tone (48+rowTap i)=rowBit i := by
  have p : (48+rowTap i)%101=shift i := by
    have := shifts i
    unfold rowTap;omega
  rw [tone,p]
  unfold shift rowBit
  rcases (show i=1 ∨ i=2 ∨ i=3 ∨ (i≠1 ∧ i≠2 ∧ i≠3) by omega) with rfl|rfl|rfl|⟨a,d,c⟩
  all_goals try rw [if_neg a,if_neg d,if_neg c,decide_eq_true d]
  all_goals decide


theorem phase (u : Nat)
    (a : tone (u+60562)=false) (b : tone (u+60590)=false)
    (c : tone (u+60599)=false) : u%101=48 := by
  have p : ∀i : Fin 101,tone (i.val+63)=false → tone (i.val+91)=false →
      tone (i.val+100)=false → i.val=48 := by decide +kernel
  apply p ⟨u%101,by omega⟩
  all_goals unfold tone at *;dsimp only
  · rw [show (u%101+63)%101=(u+60562)%101 by omega];exact a
  · rw [show (u%101+91)%101=(u+60590)%101 by omega];exact b
  · rw [show (u%101+100)%101=(u+60599)%101 by omega];exact c

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur.Ear
