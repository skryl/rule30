import Rule30.TagRelayApexSpareRun

/-! The local trace differs from Rule 30 only at the two specified edits. Check the real four-cell message both before and after the edit. -/
namespace Rule30.TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)

open HiddenTile
open HiddenTile.Holly.Home.Four (Store)
open Fir (view)
open Guardian (Mode)
open Bridge (compile output script)
namespace Repeater.Spare
open Clear (live)
open Rule30.TagRelay.Sixteen.Switch (Table)
set_option maxRecDepth 6000
set_option maxHeartbeats 1300000
variable {x y : Row} {n k : Nat} {i : Nibble} {f : Feed} {m : Mask} {r : Active}

variable {t : Nat}

open Guardian (Faults)
open Rule30.Packet (Has)

def clear (a : Mode) (b : Bool) (s : Nat) (z : Row) :=
  if b=true ∧ s=541271 then Clear.erase z 175
  else if s=2066 then Guardian.clear a z else z

private theorem earlier (x : Row) (a : Mode) (t : Nat) :
    flight x a (t+1)=
      if t+1=2066 then Guardian.clear a (Rule30.step (flight x a t))
      else Rule30.step (flight x a t) := by
  by_cases c : t+1<2066
  · rw [flight,if_pos c,flight,if_pos (by omega : t<2066),if_neg (by omega),run]
  by_cases d : t+1=2066
  · rw [if_pos d,flight,if_neg c,flight,if_pos (by omega : t<2066),show t=2065 by omega]
    rfl
  rw [if_neg d,tail _ _ (by omega),run,run]

theorem sliceStep (x : Row) (a : Mode) (b : Bool) (t : Nat) :
    slice x a b (t+1)=clear a b (t+1) (Rule30.step (slice x a b t)) := by
  rw [slice,slice,clear]
  by_cases h : b=true ∧ 541271≤t
  · rw [if_pos h,if_pos (show b=true ∧ 541271≤t+1 from ⟨h.1,by omega⟩),
      if_neg (by omega : ¬(b=true ∧ t+1=541271)),if_neg (by omega),
      show t+1-541271=t-541271+1 by omega,run]
  rw [if_neg h]
  by_cases e : b=true ∧ t+1=541271
  · rw [if_pos e,if_pos (show b=true ∧ 541271≤t+1 from ⟨e.1,by omega⟩),
      show t+1-541271=0 by omega,run,interrupt,←e.2,earlier,if_neg (by omega)]
  rw [if_neg e,if_neg (show ¬(b=true ∧ 541271≤t+1) by
    rintro ⟨q,p⟩
    have w : ¬541271≤t := fun u => h ⟨q,u⟩
    exact e ⟨q,by omega⟩),earlier]

theorem transition (x : Row) (a : Faults) (b : Mask) (n : Nat) (l : t<length) :
    trial x a b (length*n+t+1)=
      clear (a n) (b n) (t+1) (Rule30.step (trial x a b (length*n+t))) := by
  rw [Nat.add_assoc,interval _ _ _ _ (by omega),atTick _ _ _ _ l,sliceStep]

def generated (x : Row) (a : Faults) (b : Mask) (n : Nat) :=
  Rule30.step (trial x a b (length*n+2065))

theorem produced (x : Row) (a : Faults) (b : Mask) (n : Nat) :
    generated x a b n=run (board x a b n) 2066 := by
  rw [generated,atTick _ _ _ _ (by decide),slice,if_neg (by omega),
    flight,if_pos (by decide : 2065<2066)]
  rfl

theorem emission (g : Start x f m r) (a : Faults) (b : Mask) (n : Nat) :
    Has (generated x a b n) (-877) 4 (if code f (live m b) r n=5 then 6 else 0) := by
  rw [produced]
  have c := active g a b n
  change Ready _ (Bridge.drive (script (command f m n)) _) _ at c
  rw [Bridge.drive,Cross.issue] at c
  exact Loss.packet c (by unfold Bridge.gap;omega)

theorem sent (g : Start x f m r) (a : Faults) (b : Mask) (n : Nat) :
    Has (generated x a b n) (-877) 4 (if queue f r n=[] ∧ live m b n=true then 6 else 0) := by
  simpa only [armed] using emission g a b n

theorem cleared (x : Row) (a : Faults) (b : Mask) (n : Nat) :
    trial x a b (length*n+2066)=Guardian.clear (a n) (generated x a b n) := by
  rw [show length*n+2066=length*n+2065+1 by omega,transition _ _ _ _ (by decide)]
  simp [clear,generated]

theorem received (g : Start x f m r) (a : Faults) (b : Mask) (n : Nat) :
    Has (trial x a b (length*n+2066)) (-877) 4 (Guardian.packet (code f (live m b) r n) (a n)) := by
  rw [cleared]
  intro j l
  have h := (emission g a b n j l).symm
  rw [Guardian.clear,h,Guardian.packet]
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl <;>
    cases a n <;> by_cases p : code f (live m b) r n=5 <;> simp [p] <;> decide

theorem lateHigh (g : Start x f m r) (a : Faults) (b : Mask) (n : Nat)
    (h : queue f r (n+1)=[] ∧ m (n+1)=true) :
    Rule30.step (trial x a b (length*n+541270)) 175=true := by
  have v := pendingHigh _ (alias f m n) (active g a b n) (a n)
    (by rw [produces,armed];exact h)
  rw [atTick _ _ _ _ (by decide),slice,if_neg (by omega)]
  rw [show 541271=541270+1 by decide,tail _ _ (by decide),run,run] at v
  exact v

end Repeater.Spare


end Rule30.TagRelay.Apex
