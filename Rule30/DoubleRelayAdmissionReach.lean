import Rule30.DoubleRelayAdmissionImpact

/-!
The crossing and payload observations correspond to the ordinary
source orbit at every turn, including the turn closing a cycle.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission

def source (d : Word) (z : Bits) (n : Nat) :=
  iterateSource CTS.next (CTS.initial (tag d.length) (original d z)) n

theorem succ {p : CTS.Program} (c : CTS.Config p) (n : Nat) :
    iterateSource CTS.next c (n+1)=CTS.next (iterateSource CTS.next c n) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact ih (CTS.next c)

theorem inside (d : Word) (z : Bits) (k : Nat)
    (start : source d z (phases d.length*k)=here d z k 0)
    (p : Nat) (u : p≤phases d.length) :
    source d z (phases d.length*k+p)=here d z k p := by
  induction p with
  | zero => exact start
  | succ p ih =>
    rw [←Nat.add_assoc]
    have v : source d z (phases d.length*k+p+1)=CTS.next (source d z (phases d.length*k+p)) :=
      succ _ _
    rw [v,ih (by omega),ordinary _ _ _ _ (by omega)]

theorem reached (d : Word) (z : Bits) (k p : Nat) (u : p≤phases d.length) :
    source d z (phases d.length*k+p)=here d z k p := by
  apply inside _ _ _ _ _ u
  induction k with
  | zero => exact (initial d z).symm
  | succ k ih => rw [Nat.mul_succ,inside _ _ _ ih _ (Nat.le_refl _),reset]

theorem faithful (d : Word) (z : Bits) (k p : Nat) (l : p<phases d.length) :
    (source d z (phases d.length*k+p)).tape.head?=
      some (sourceRead d (input d z) k p) := by
  rw [reached _ _ _ _ (by omega),heads _ _ _ _ l]

theorem live (d : Word) (z : Bits) :
    ¬Halts CTS.next CTS.halted (CTS.initial (tag d.length) (original d z)) := by
  rintro ⟨n,u⟩
  change CTS.halted (source d z n) at u
  let p := phases d.length
  have l : n%p<p := Nat.mod_lt _ (show 0<p by unfold p phases;omega)
  rw [←Nat.div_add_mod n p,reached d z _ _ (Nat.le_of_lt l)] at u
  exact awake _ _ _ _ l u

theorem behind (d : Word) (z : Bits) (k j : Nat) (l : j<d.length) :
    let x := input d z
    (source d z (phases d.length*k+(j+2))).tape=
      (old d k).drop j++(true::waiting (raw x (cross d k j 2),raw x (cross d k j 3))) := by
  rw [reached _ _ _ _ (by unfold phases;omega)]
  exact stored _ _ _ _ l

theorem emitted (d : Word) (z : Bits) (k : Nat) :
    (source d z (phases d.length*k+(d.length+3))).tape=payload (spin z k) := by
  rw [reached _ _ _ _ (by unfold phases;omega)]
  change queue (old d k) (spin z k) (d.length+3)=_
  have e := bodyAt (old d k) (spin z k) 0
  rwa [bodyStart,old_length,Nat.add_zero] at e

theorem signalAt (d : Word) (z : Bits) (k i : Nat) (u : i<6) :
    let t := Serial.seenTime (marker d k i)
    signal.fires (run (input d z) t) ↔
      (source d z (phases d.length*k+(d.length+3+i))).tape.head?=some true := by
  rw [reached _ _ _ _ (by unfold phases;omega)]
  have g := (written d z (marker d k i)).seen
  rw [←run_add,show Serial.writeTime (marker d k i)+455=Serial.seenTime (marker d k i) by
    unfold Serial.writeTime Serial.seenTime;omega,atMarker _ _ _ _ u] at g
  have e := bodyAt (old d k) (spin z k) i
  rw [old_length] at e
  change (alarm 0).fires (run (input d z) (Serial.seenTime (marker d k i))) ↔
    (queue (old d k) (spin z k) (d.length+3+i)).head?=some true
  rw [e,(arm _ _ _ u).2,alarm,g.read,pulse]
  simp

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission
