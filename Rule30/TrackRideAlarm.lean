import Rule30.TrackRideBanks

/-! A fixed, simultaneous 25-cell report. Its western subword
can occur at just one raw tick after a register reaches site −3.
The eastern command cells decide whether it occurs then. -/
namespace Rule30.TrackRide
open RightMemory (Ready col)
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 7000

def mark : Nat := 0x106552f
def sensor (n : Nat) (h : 0<n) : Detector where
  start := -13
  pattern := List.ofFn (fun i : Fin n => mark.testBit i.val)
  nonempty := by
    intro e
    have r := congrArg List.length e
    rw [List.length_ofFn,List.length_nil] at r
    omega

def alarm := sensor 25 (by decide)

variable {x : Row} {b : Bool}

theorem fires : alarm.fires x ↔ ∀i : Fin 25,x (-13+↑i.val)=mark.testBit i.val := by
  suffices ∀n : Nat,∀l : 0<n,(sensor n l).fires x ↔
      ∀i : Fin n,x (-13+↑i.val)=mark.testBit i.val from this _ _
  intro n l
  simp only [Detector.fires,sensor,List.get_eq_getElem,List.getElem_ofFn]
  rw [List.length_ofFn]

theorem end_bit (h : alarm.fires x) : x 11=true :=
  (fires.mp h ⟨24,by decide⟩).trans (by decide +kernel)

private theorem near : ∀q : Fin 2,∀r : Fin 10,
    (∀i : Fin 11,col (q.val+i.val) r.val=mark.testBit (10-i.val)) →
    10*q.val+r.val=5 := by decide +kernel

private theorem gone : ∀q : Fin 101,∀r : Fin 10,
    ¬∀i : Fin 13,col (q.val+i.val) r.val=mark.testBit (12-i.val) := by decide +kernel

theorem appointment (h : Ready x (-3) b) (s : Nat) (e : alarm.fires (run x s)) : s=5 := by
  have a (n : Nat) : run x s (-3+↑(s/10:Nat)-↑n)=col n (s%10) := by
    have u := Marker.columns (h.travel (s/10)) (s%10) (by omega) n
    rwa [←run_add,show 10*(s/10)+s%10=s by omega] at u
  by_cases r : s<20
  · rw [show s=10*(s/10)+s%10 by omega]
    apply near ⟨s/10,by omega⟩ ⟨s%10,by omega⟩
    intro i
    have g := fires.mp e ⟨10-i.val,by omega⟩
    dsimp only at g ⊢
    rw [←a,show (-3:Int)+↑(s/10:Nat)-↑(s/10+i.val:Nat)=-13+↑(10-i.val:Nat) by omega,g]
  exfalso
  apply gone ⟨(s/10-2)%101,by omega⟩ ⟨s%10,by omega⟩
  intro i
  have g := fires.mp e ⟨12-i.val,by omega⟩
  dsimp only at g ⊢
  rw [Marker.mod_col,show ((s/10-2)%101+i.val)%101=(s/10-2+i.val)%101 by omega,←Marker.mod_col,
    ←a,show (-3:Int)+↑(s/10:Nat)-↑(s/10-2+i.val:Nat)=-13+↑(12-i.val:Nat) by omega,g]

end Rule30.TrackRide
