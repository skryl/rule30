import Rule30.CompassFourMarkerCheck

/-!
The word 111001010 at physical sites 0 through 8 marks the base
row. A future step of the NAND engine never reproduces this word.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Four.Signed
open Quick.Decade (cycle round)

def alarm : Detector :=
  ⟨0,[true,true,true,false,false,true,false,true,false],by decide⟩

theorem alarm.iff (x : Row) :
    alarm.fires x ↔ ∀ i : Nat, i<9 → x i=(167:Nat).testBit i := by
  have e : ∀ i : Fin alarm.pattern.length, alarm.pattern.get i=(167:Nat).testBit i.val :=
    by decide +kernel
  constructor
  · intro h i hi
    have g := (h ⟨i,hi⟩).trans (e ⟨i,hi⟩)
    simpa only [show alarm.start=0 by rfl,Int.zero_add] using g
  intro h i
  rw [e,show alarm.start=0 by rfl,Int.zero_add]
  exact h i.val i.isLt

theorem alarm.now : alarm.fires base := by
  rw [alarm.iff]
  intro i hi
  rw [base,Quick.Decade.row,show (i:Int)+1=1+i by omega,Quick.Decade.east]
  exact (show ∀ j : Fin 9, literal.testBit j.val=(167:Nat).testBit j.val by decide) ⟨i,hi⟩

theorem clean (n : Nat) :
    (round literal n).testBit 0=true ∧ (round literal n).testBit 1=true := by
  cases n with
  | zero => decide
  | succ n =>
    have h := Quick.Decade.claim (Quick.Decade.stable armed n)
    exact ⟨h.2.1,h.2.2.1⟩

theorem alarm.future {t : Nat} (p : 0<t) : ¬alarm.fires (run base t) := by
  obtain ⟨n,u,lo,hi,rfl⟩ : ∃ n u : Nat, 0<u ∧ u≤10 ∧ t=10*n+u :=
    ⟨(t-1)/10,(t-1)%10+1,by omega,by omega,by omega⟩
  intro h
  apply Marker.absent (clean n).1 (clean n).2 lo hi
  intro i hi'
  have e := (alarm.iff _).mp h i hi'
  rw [shifted,Quick.Decade.phase armed n u hi,show (i:Int)+1=1+i by omega,Quick.Decade.east] at e
  exact e

theorem event (t : Nat) : alarm.fires (run base t) ↔ t=0 := by
  cases t with
  | zero => exact ⟨fun _ => rfl,fun _ => alarm.now⟩
  | succ t => exact ⟨fun h => False.elim (alarm.future (by omega) h),by omega⟩

end Rule30.Rotor.Front.Pair.Compass.Four.Signed
