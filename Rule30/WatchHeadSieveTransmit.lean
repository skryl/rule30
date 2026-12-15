import Rule30.WatchHeadSieveDriven

/-! Independent single-cell intervention on the first generated one.
In the edited history the two common early raw pulses are unchanged.
The later armed pin is high and the detector is silent forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve.Driven
open Watched.Control (build)

def edited := flip (run (start [true]) 196) 242
private def before := iterateSource advance (input .one) 9
private def changed := whole before 16 ^^^ 2^241
private def fresh := rebuild changed 4 >>> 26

set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 8000000

private theorem startEdit :
    edited=build (Watched.Control.ground 16) changed := by
  have a : prior (input .one) 9 := fun j h => (certified .one).1 j (by change j<151;omega)
  obtain ⟨b,e,_⟩ := history (enabled _) a
  have v : gate before=false := by decide +kernel
  have s := (stage b (t:=16) (by decide) (.inr v)).2.2
  change flip (run (station (charge (tape .one))) (20*9+16)) 242=_
  rw [run_add,e,s,show (242:Int)=1+↑(241:Nat) by decide,rev]
  rfl

private theorem repaired :
    allowed fresh ∧ run edited 4=station fresh ∧ ∀ j<4, ¬guarded.fires (run edited j) := by
  have p : ∀ j : Fin 4,
      (Watched.Control.clock (16+j.val)=false → (rebuild changed j.val).testBit 0=false) ∧
      rebuild changed j.val/64%2^27≠0x12ae8f := by decide +kernel
  have e : field 20 (rebuild changed 4) := by decide +kernel
  have a (j : Nat) (l : j≤4) :
      run edited j=build (Watched.Control.ground (16+j)) (rebuild changed j) := by
    induction j with
    | zero => exact startEdit
    | succ j ih =>
      rw [run,ih (by omega),Sentry.step _ _ (p ⟨j,by omega⟩).1,rebuild,Nat.add_assoc]
  obtain ⟨v,w⟩ := leaves e
  refine ⟨v,?_,?_⟩
  · rw [a _ (by decide),show Watched.Control.ground (16+4)=Watched.Control.ground 0 from
        (Watched.Control.period 10).trans (Watched.Control.period 0)]
    exact congrArg (build (Watched.Control.ground 0)) w
  intro j l
  rw [a _ (by omega),compare]
  exact (p ⟨j,l⟩).2

private theorem muted :
    prior fresh 189 ∧ armed (landing fresh 189) 12=true ∧
    (landing fresh 189).testBit 32=true := by
  have g : inspect (endpoint true 12) 189 fresh=true := by decide +kernel
  obtain ⟨a,b⟩ := inspected g
  rw [endpoint,Bool.and_eq_true,beq_iff_eq] at b
  exact ⟨a,b⟩

theorem suppression : ¬guarded.eventually edited := by
  obtain ⟨a,e,d⟩ := repaired
  obtain ⟨h,p,k⟩ := muted
  have v := Sieve.delivery a h p
  have k1 : run (station fresh) (20*189+4) 33=true := by
    rw [(exposed a h).1]
    exact (Watched.Control.right _ _ 32).trans k
  rintro ⟨t,f⟩
  by_cases u : t<4
  · exact d _ u f
  rw [show t=4+(t-4) by omega,run_add,e] at f
  exact Bool.false_ne_true ((v.mp ⟨_,f⟩).symm.trans k1)

theorem changedPin :
    run edited 3788 33=true ∧
    (∀ b, guarded.eventually (trial (run edited 3788) 33 b) ↔ b=false) := by
  obtain ⟨a,e,_⟩ := repaired
  obtain ⟨h,p,k⟩ := muted
  rw [show 3788=4+(20*189+4) by decide,run_add,e,(exposed a h).1]
  exact ⟨(Watched.Control.right _ _ 32).trans k,selection p⟩

theorem send (b : Bool) :
    guarded.eventually (trial (run (encode.row [true]) 196) 242 b) ↔ b=false := by
  rw [mounted]
  have e := generated.2.2.2
  cases b
  · rw [←e,identity]
    exact ⟨fun _ => rfl,fun _ => ⟨2840,by rw [←run_add];exact first.1⟩⟩
  have q : trial (run (start [true]) 196) 242 true=edited := by rw [edited,flip,e];rfl
  rw [q]
  exact ⟨fun f => False.elim (suppression f),fun f => False.elim (Bool.false_ne_true f.symm)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve.Driven
