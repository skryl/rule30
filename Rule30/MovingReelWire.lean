import Rule30.MovingReelSwitch

/-! A remote Rule 110 result travels on a period-four western
carrier. A common four-tick command shifts the literal bit left
by two. A receiver sets the other two physical pins to A and 1. -/
namespace Rule30.MovingReel
open CyclicScan
open Routing (Op)
open Routing.Op (LeftEq readied)

def convert : Op := ⟨6,8,86,4⟩
def hop : Op := ⟨4,6,29,3⟩
def arm (a : Bool) : Op := ⟨8,13,if a then 220 else 40,8⟩

def nandPins (a v : Bool) : Register := ⟨a,true,v⟩

theorem nandPins.answer (a v : Bool) : (nandPins a v).answer=(!(a && v)) := by decide +revert

def conductor (m : Nat) (y : Row) : Row :=
  Nat.rec y (fun _ z => hop.load z) m

def remote (m : Nat) (a : Bool) (y : Row) :=
  (carry true false).load (convert.load (conductor m ((arm a).load y)))

theorem convert.safe : convert.Safe := by
  exact ⟨by decide,by decide,by decide +kernel⟩

theorem hop.safe : hop.Safe := by
  exact ⟨by decide,by decide,by decide +kernel⟩

theorem arm.safe (a : Bool) : (arm a).Safe := by
  cases a <;> exact ⟨by decide,by decide,by decide +kernel⟩

theorem convert.test (v : Bool) :
    ∀j : Fin 16, convert.gate 3 (pins v true false)
      (pins (save v).a (save v).b (save v).c) j.val=true := by decide +revert +kernel

theorem hop.test (v : Bool) :
    let z := pins (save v).a (save v).b (save v).c
    ∀j : Fin 4, hop.gate 3 z z j.val=true := by decide +revert +kernel

theorem arm.test (a v : Bool) :
    ∀j : Fin 8, (arm a).gate 3 (pins (save v).a (save v).b (save v).c)
      (pins a true v) j.val=true := by decide +revert +kernel

variable {x y : Row} {s : Register} {a v : Bool} {m : Nat}

theorem converted (l : LeftEq x (convert.load y)) (g : Holds x v true false) :
    LeftEq (CyclicScan.Twin.after x 6 (-2)) y ∧ (save v).placed (CyclicScan.Twin.after x 6 (-2)) := by
  obtain ⟨q,u⟩ := readied convert.safe l
  have r := Op.act convert.safe q g (convert.test v)
  rw [CyclicScan.Twin.turn convert x (-2) (by decide)] at u r
  exact ⟨u,r⟩

theorem hop.move (l : LeftEq x (hop.load y)) (g : (save v).placed x) :
    LeftEq (CyclicScan.Twin.after x 4 (-2)) y ∧ (save v).placed (CyclicScan.Twin.after x 4 (-2)) := by
  obtain ⟨q,u⟩ := readied hop.safe l
  have r := Op.act hop.safe q g (hop.test v)
  rw [CyclicScan.Twin.turn hop x (-2) (by decide)] at u r
  exact ⟨u,r⟩

theorem arm.move (l : LeftEq x ((arm a).load y)) (g : (save v).placed x) :
    LeftEq (CyclicScan.Twin.after x 8 (-5)) y ∧
      (nandPins a v).placed (CyclicScan.Twin.after x 8 (-5)) := by
  obtain ⟨q,u⟩ := readied (arm.safe a) l
  have r := Op.act (arm.safe a) q g (arm.test a v)
  rw [CyclicScan.Twin.turn (arm a) x (-5) (by change (8:Int)-13= -5;decide)] at u r
  exact ⟨u,r⟩

theorem remote.send (l : LeftEq x (remote m a y)) (g : s.placed x) :
    run x 4 0=s.answer ∧
    LeftEq (CyclicScan.Twin.after x 11 (-5)) (conductor m ((arm a).load y)) ∧
      (save s.answer).placed (CyclicScan.Twin.after x 11 (-5)) := by
  obtain ⟨o,j,p⟩ := Holds.step (u:=true) (v:=false)
    (y:=convert.load (conductor m ((arm a).load y))) g l
  have r := converted (y:=conductor m ((arm a).load y)) j p
  rw [show after x=CyclicScan.Twin.after x 5 (-3) by
    funext i;rw [after,CyclicScan.Twin.after,ForwardLoom.Braid.view];congr 1;omega,
    CyclicScan.Twin.combine] at r
  exact ⟨o,r⟩

end Rule30.MovingReel
