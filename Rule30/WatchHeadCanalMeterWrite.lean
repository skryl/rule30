import Rule30.WatchHeadCanalMeterFlow
import Rule30.WatchHeadSirenWire

/-! The write site and the second data bit are separate switches.
At reread, the entire continuation east of that data bit is free. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter
open Packet

variable {x : Row} {b : Bool}

theorem single (a : Lower x 0 12) : Single x true := by
  have p : x (-13)=true := a 13
  have u : x (-12)=false := a 12
  have h : x (-7)=true := a 7
  simp [Single,tape,bits,wait,p,u,h]

theorem pairHigh (a : Lower x 0 31) : Stored x true := by
  refine ⟨a.west.phase (by decide),?_⟩
  have h : ∀i : Fin 39,(storage true).testBit i.val=ground 31 (40-i.val) := by decide +kernel
  intro i l
  rw [show (-40:Int)+↑i=0-↑(40-i:Nat) by omega,a]
  exact h ⟨i,l⟩

theorem Ready.bit (a : Ready x b) : operand x=b :=
  (a.2 4 (by decide)).symm.trans (by cases b <;> decide)

theorem Stored.pair (a : Stored x b) : Pair x b := by
  have p : x (-13)=true := (a.2 27 (by decide)).symm.trans (by cases b <;> decide)
  have u : x (-12)=true := (a.2 28 (by decide)).symm.trans (by cases b <;> decide)
  have h : x (-7)=true := (a.2 33 (by decide)).symm.trans (by cases b <;> decide)
  have t : x (-2)=b := (a.2 38 (by decide)).symm.trans (by cases b <;> decide)
  simp [Pair,tape,bits,wait,p,u,h,t]

theorem Ready.set (a : Ready x b) (v : Bool) : Ready (trial x 5 v) v := by
  have h : ∀i : Fin 7,(frame v).testBit i.val=if i.val=4 then v else (frame b).testBit i.val := by
    cases b <;> cases v <;> decide +kernel
  refine ⟨?_,?_⟩
  · intro i;rw [trial,if_neg (by omega),a.1]
  intro i l
  simp only [trial,show (1:Int)+↑i=5 ↔ i=4 by omega,←a.2 i l]
  exact h ⟨i,l⟩

theorem Stored.set (a : Stored x b) (v : Bool) : Stored (trial x (-2) v) v := by
  have h : ∀i : Fin 39,(storage v).testBit i.val=
      if i.val=38 then v else (storage b).testBit i.val := by
    cases b <;> cases v <;> decide +kernel
  refine ⟨?_,?_⟩
  · intro i;rw [trial,if_neg (by omega),a.1]
  intro i l
  simp only [trial,show (-40:Int)+↑i= -2 ↔ i=38 by omega,←a.2 i l]
  exact h ⟨i,l⟩

theorem Ready.controls (a : Ready x b) (v w : Bool) :
    let y := trial x 5 v
    let z := run y 19
    Single y true ∧ operand y=v ∧ Pair z v ∧ Single (run y 26) v ∧
      Pair (trial z (-2) w) w ∧ Single (run (trial z (-2) w) 7) w := by
  have m := a.set v
  have p := m.write
  dsimp only
  rw [show 26=19+7 by decide,run_add]
  exact ⟨single m.1,m.bit,p.pair,p.read,(p.set w).pair,(p.set w).read⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter
