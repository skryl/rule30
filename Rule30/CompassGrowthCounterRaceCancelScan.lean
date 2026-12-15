import Rule30.CompassGrowthCounterRaceCancelMarker

/-!
The collision invariant supplies the raw marker at both phases
used by the unbounded transfer. Only the short near tests require
the mask. The far tests all lie in the periodic region.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel
open Queue.Flare (bit same)
open Center (word_bit)
open Center.Reverse (word short)
open Beacon (PinsAt write test)

variable {t : Nat} {z : Row} {b : Bool}

private theorem five (i : Fin 512) (h : (limit 5).testBit i.val=true) :
    i.val.testBit 2=false ∧ i.val.testBit 3=true := by decide +revert +kernel

private theorem nine (i : Fin 512) (h : (limit 9).testBit i.val=true) :
    i.val.testBit 1=true ∧ i.val.testBit 2=true ∧ i.val.testBit 3=true := by decide +revert +kernel

theorem near (a : stable z) (e : (3+t)%11=Beacon.phase b) :
    PinsAt (run z t) b (Beacon.edge 0) ∧ run z t (Beacon.edge 0)=b := by
  have f := a t
  rw [e] at f
  have g : Beacon.edge 0-1=Queue.Flare.gate 0+↑(1:Nat) := by unfold Beacon.edge;omega
  have u : Beacon.edge 0+1=Queue.Flare.gate 0+↑(3:Nat) := by unfold Beacon.edge;omega
  cases b with
  | false =>
    have r := five ⟨word (run z t) (Queue.Flare.gate 0) 9,short ..⟩ f.2
    dsimp only at r
    rw [word_bit _ _ (by decide),word_bit _ _ (by decide)] at r
    exact ⟨by rw [PinsAt,if_neg (by decide),u];exact r.2,r.1⟩
  | true =>
    have r := nine ⟨word (run z t) (Queue.Flare.gate 0) 9,short ..⟩ f.2
    dsimp only at r
    rw [word_bit _ _ (by decide),word_bit _ _ (by decide),word_bit _ _ (by decide)] at r
    rw [PinsAt,if_pos rfl,g,u]
    exact ⟨⟨r.1,r.2.2.trans r.2.1.symm⟩,r.2.1⟩

theorem far (a : stable z) (e : (3+t)%11=Beacon.phase b) {d : Nat} (h : 0<d) :
    PinsAt (run z t) b (Beacon.probe 0 d) ∧ run z t (Beacon.probe 0 d)=(!b) := by
  have f := a t
  rw [e] at f
  have l (v : Int) (g : v≤1) :
      run z t (Beacon.probe 0 d+v)=bit (18+39*↑(Beacon.phase b)+2+v) := by
    rw [f.1 _ (by unfold Beacon.probe Beacon.edge Queue.Flare.gate;omega)]
    apply same
    unfold Beacon.probe Beacon.edge Queue.Flare.gate color
    omega
  have u := l 0 (by decide)
  rw [Int.add_zero] at u
  cases b
  · exact ⟨(l 1 (by decide)).trans (by decide),u.trans (by decide)⟩
  have k := l (-1) (by decide)
  rw [←Int.sub_eq_add_neg] at k
  rw [PinsAt,if_pos rfl,u,l 1 (by decide),k]
  decide

theorem scan (a : stable z) (e : (3+t)%11=Beacon.phase b) (d : Nat) :
    let y := run z t
    let j := Beacon.probe 0 d
    PinsAt y b j ∧ test y b j=decide (d=0) ∧
      write y b j=if d=0 then !b else b := by
  cases d with
  | zero =>
    obtain ⟨f,r⟩ := near a e
    simp only [Beacon.probe,Int.natCast_zero,Int.mul_zero,Int.sub_zero]
    exact ⟨f,by simp [test,r],by rw [Beacon.transfer f,r];rfl⟩
  | succ d =>
    obtain ⟨f,r⟩ := far a e (Nat.zero_lt_succ d)
    exact ⟨f,by simp [test,r],by rw [Beacon.transfer f,r,Bool.not_not];rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel
