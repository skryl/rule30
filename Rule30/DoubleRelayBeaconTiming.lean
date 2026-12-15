import Rule30.DoubleRelayBeaconEdit

/-! The two potential completion positions differ by the entire length
of W. On reversing a selector exactly those two sites in time change
in the column, every round thereafter. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Serial.Alternate.Beacon
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

open Beat (trace)
open PeriodTest.Pulse

def choiceTime (d : Data) (i : Nat) := atPhase d i=early d ∨ atPhase d i=late d

theorem toggled (d : Data) (g : Good d) (b : Bool) (i : Nat) :
    ¬(signal d b i=0 ↔ signal d (!b) i=0) ↔ choiceTime d i := by
  have h := order d
  rw [reaches _ g,reaches _ g,switched,choiceTime]
  cases lane d b i <;> simp [finishAt] <;> omega

theorem seeds (d : Data) (g : Good d) (b : Bool) (t : Nat) :
    trace (input d b) t≠trace (input d (!b)) t ↔
      ∃ i,t=6566*i+1253 ∧ choiceTime d i := by
  rw [Flow.compare (track d g b).packets.view (track d g (!b)).packets.view
    (fun i _ h => Flow.initialAgreement _ _ _ i h)]
  simp only [toggled d g]

theorem changed (d : Data) (g : Good d) (b : Bool) (k t : Nat) :
    trace (input d b) t≠edited d b k t ↔
      ∃ i,t=6566*i+1253 ∧ k*turns d≤i ∧ choiceTime d i := by
  rw [Flow.compare (track d g b).packets.view (changedView d g b k).view
    (fun i _ h => ((track d g b).spliceAgreement (replacement _ g b k) i h).symm)]
  apply exists_congr
  intro i
  by_cases a : i<k*turns d
  · simp [revised,a,Nat.not_le.mpr a]
  simp [revised,a,Nat.le_of_not_gt a,toggled d g]

theorem shift (d : Data) (b : Bool) (j : Nat) :
    if swap b j then arrival d b j=arrival d (!b) j+6566*d.w.length
    else arrival d (!b) j=arrival d b j+6566*d.w.length := by
  have e : swap (!b) j=!(swap b j) := by unfold swap;split <;> rfl
  unfold arrival index
  rw [e]
  cases swap b j <;> simp [finishAt,early,late,span] <;> omega

theorem different (d : Data) (b : Bool) (j : Nat) :
    arrival d b j≠arrival d (!b) j := by
  have e := shift d b j
  have l := d.pos
  split at e <;> omega

theorem letters (d : Data) (g : Good d) (b : Bool) (k j : Nat)
    (u : j<(block d (swap b k)).length) :
    let n := k*turns d+(j+2)
    high (Pent.read (run (input d b) (returnTime n)))=(block d (swap b k))[j] := by
  exact Option.some.inj ((read d g b _).2.symm.trans (payload d b k j u))

theorem fifo (d : Data) (g : Good d) (b : Bool) (k : Nat) :
    List.ofFn (fun j : Fin (block d (swap b k)).length =>
      high (Pent.read (run (input d b) (returnTime (k*turns d+(j.val+2))))))=
        block d (swap b k) := by
  apply List.ext_getElem (by simp)
  intro j l u
  rw [List.getElem_ofFn]
  exact letters d g b k j u

theorem lastAtPort (d : Data) (g : Good d) (b : Bool) (k : Nat) :
    Pent.read (run (input d b) (arrival d b k+532))=0 ∧
    (queue d b (index d b k)).head?=some true := by
  have e : signal d b (index d b k)=0 := (hits d g b _).mpr ⟨k,rfl⟩
  rw [show arrival d b k+532=writeTime (index d b k)+5903 by unfold writeTime arrival;omega,
      run_add,((track d g b).written _).arrival.2.readout,e,decoded,e]
  exact ⟨rfl,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Serial.Alternate.Beacon
