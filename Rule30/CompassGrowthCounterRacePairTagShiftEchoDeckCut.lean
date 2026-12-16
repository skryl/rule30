import Rule30.CompassGrowthCounterRacePairTagShiftEchoDeckQueue

/-!
A single site of the simultaneous vector can change its own
later V report. All preceding V reports are preserved as well
as that item's original C and U reports. The diagnostic edit
occurs at the same time for every index.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo
namespace Deck

def intervene (n m c : Nat) (b : Bool) (v : Stream) (j : Nat) :=
  let z := row c m b v
  Guard.splice (run z) (meet m c) (Payload.flip (run z (meet m c)) (site n m (meet m c) j))

variable {n m c i j : Nat} {b : Bool} {v : Stream}

theorem edited (a : room n m c) (l : j≤m) (b : Bool) (v : Stream) :
    intervene n m c b v j=
      Cut.edit n m c b (Payload.Parse.data (input c m b v)) j (distance m c j) := by
  dsimp only [intervene,row,Cut.edit,Payload.Cut.broken]
  rw [Parse.installed a,(layout a l).2,(dates a l).2.2.1]

theorem effect (a : sufficient n m c) (l : j≤m) (b : Bool) (v : Stream) :
    Cut.Reads (feed (intervene n m c b v j) n m c) c j b (v j) (v j) (!v j) := by
  obtain ⟨p,q⟩ := (dates a.1 l).2.2.2
  have h := Cut.second_leg (setup a b (Payload.Parse.data (input c m b v))) l p q
  rw [Parse.bits a.1 b v l] at h
  rw [edited a.1 l]
  exact h

theorem previous_packet (a : ready n m c b v) (l : j≤m) (p : i<j) (d : Nat) :
    packet (Cut.altered n m c b v j d 2) (Cut.crossing c 2 i)=some (v i) := by
  have h := Cut.sealed (g:=Cut.crossing c 2 i) (fun t e =>
    Cut.prior (t:=t) n m c b v j d 2 (by unfold Cut.crossing at *;omega))
  have q : packet (lanes n m c b v 2) (Cut.crossing c 2 i)=some (v i) := by
    rw [packet_two a,Payload.offer,if_pos (by unfold Cut.crossing;omega),
      show (Cut.crossing c 2 i-4*c)/2=i by unfold Cut.crossing;omega]
  change Payload.sample _ (11*Cut.crossing c 2 i) (closed _ _)=_
  rw [h,Payload.sample,Cut.prior _ _ _ _ _ _ _ _ (by unfold Cut.crossing;omega),
    Cut.prior _ _ _ _ _ _ _ _ (by unfold Cut.crossing;omega)]
  exact q

theorem earlier (a : sufficient n m c) (l : j≤m) (p : i<j) (b : Bool) (v : Stream) :
    report (feed (intervene n m c b v j) n m c) (11*Cut.target c i)=
      some (showWord b (V (v i))) := by
  let w := Payload.Parse.data (input c m b v)
  have q := setup a b w
  have h := Cut.dates (j:=i) a.1 (by omega)
  have k := a.1
  unfold room at k
  have u := boundary_report (Cut.timing q j (distance m c j)
    (t:=11*Cut.target c i) (.inr h.2.2.2) (by omega))
  rw [edited a.1 l,u]
  change some (decode (Cut.altered n m c b w j (distance m c j) 0)
    (Cut.altered n m c b w j (distance m c j) 1)
    (Cut.altered n m c b w j (distance m c j) 2) _ _)=_
  rw [decode,show Cut.target c i+1=Cut.crossing c 2 i by unfold Cut.target Cut.crossing;omega,
    previous_packet q l p,turn,decide_eq_true (by unfold delay Cut.target Cut.crossing;omega),
    Bool.and_true,show w i=v i from Parse.bits a.1 b v (by omega)]
  rfl

end Deck

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
