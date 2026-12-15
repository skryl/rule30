import Rule30.DoubleRelayFreshImpact

/-!
Ordinary source execution for all four seeds. Both newly generated
symbols lie behind every unread old symbol. They return as the next
two source heads and determine the later physical signal.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh

def source (s : Supply) (z : Bits) (n : Nat) :=
  iterateSource CTS.next (CTS.initial (tag s.later) (start s.initial z)) n

theorem inside (s : Supply) (z : Bits) (k : Nat)
    (h : source s z (phases s.later*k)=here s z k 0)
    (p : Nat) (u : p≤phases s.later) :
    source s z (phases s.later*k+p)=here s z k p := by
  induction p with
  | zero => exact h
  | succ p ih =>
    rw [←Nat.add_assoc]
    have v : source s z (phases s.later*k+p+1)=CTS.next (source s z (phases s.later*k+p)) :=
      Admission.succ _ _
    rw [v,ih (by omega),ordinary _ _ _ _ (by omega)]

theorem reached (s : Supply) (z : Bits) (k p : Nat) (u : p≤phases s.later) :
    source s z (phases s.later*k+p)=here s z k p := by
  apply inside _ _ _ _ _ u
  induction k with
  | zero => exact (initial s z).symm
  | succ k ih => rw [Nat.mul_succ,inside _ _ _ ih _ (Nat.le_refl _),reset]

theorem awake (s : Supply) (z : Bits) (k p : Nat) (u : p<phases s.later) :
    ¬CTS.halted (here s z k p) :=
  (advance (old s k) s.later (spin z k) (old_length _ _) p u).1

theorem live (s : Supply) (z : Bits) :
    ¬Halts CTS.next CTS.halted (CTS.initial (tag s.later) (start s.initial z)) := by
  rintro ⟨n,u⟩
  change CTS.halted (source s z n) at u
  let p := phases s.later
  have l : n%p<p := Nat.mod_lt _ (show 0<p by unfold p phases;omega)
  rw [←Nat.div_add_mod n p,reached s z _ _ (Nat.le_of_lt l)] at u
  exact awake _ _ _ _ l u

theorem behind (s : Supply) (z : Bits) (k p : Nat) (l : p≤s.later.length) :
    let y := panel (input s z) (held s k p)
    (source s z (phases s.later*k+(p+4))).tape=(old s k).drop p++[true,y.1,y.2] := by
  rw [reached _ _ _ _ (by unfold phases;omega)]
  exact pendingWord _ _ _ _ l

theorem returned (s : Supply) (z : Bits) (k : Nat) :
    let x := input s z
    let a := raw x (index s k 2)
    let b := raw x (index s k 5)
    (source s z (phases s.later*k+(s.later.length+5))).tape=[a,b,true] ∧
    raw x (reuse s k 0)=a ∧ raw x (reuse s k 1)=b := by
  rw [reached _ _ _ _ (by unfold phases;omega)]
  exact (fifoInput _ _ _).2.2

theorem emitted (s : Supply) (z : Bits) (k : Nat) :
    let x := input s z
    let y := (raw x (index s k 2),raw x (index s k 5))
    (source s z (phases s.later*k+(s.later.length+8))).tape=payload y := by
  rw [reached _ _ _ _ (by unfold phases;omega)]
  exact (fifoUse _ _ _).2

theorem signalAt (s : Supply) (z : Bits) (k i : Nat) (u : i<6) :
    let t := Serial.seenTime (marker s k i)
    signal.fires (run (input s z) t) ↔
      (source s z (phases s.later*k+(s.later.length+8+i))).tape.head?=some true := by
  rw [reached _ _ _ _ (by unfold phases;omega)]
  have g := (written s z (marker s k i)).seen
  rw [←run_add,show Serial.writeTime (marker s k i)+455=Serial.seenTime (marker s k i) by
    unfold Serial.writeTime Serial.seenTime;omega,atMarker _ _ _ _ u] at g
  change (alarm 0).fires (run (input s z) (Serial.seenTime (marker s k i))) ↔
    (queue (old s k) s.later (spin z k) (s.later.length+8+i)).head?=some true
  rw [(transfer _ _ _ _).1,(arm _ _ _ u).2,alarm,g.read,pulse]
  simp

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh
