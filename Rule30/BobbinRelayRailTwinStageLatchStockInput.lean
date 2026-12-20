import Rule30.BobbinRelayRailTwinStageLatchStockPlan

/-! The first 26 ticks of the interface operate on the literal program.
Only the unused western part of the input encodes a delayed request. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Latch.Stock
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

variable {x : Tape} {n j : Nat} {b : Bool}

theorem head (h : At x n (history j b)) (w : Window (passes x 26) n 2932 program) :
    Window x n 2932 (plate (fire j b)) := by
  have e := select (x:=passes x 26) (j:=j) (b:=b) (by rw [cancel]; exact h) w
  rwa [cancel] at e

theorem regroup {s t : Tape} {l : Nat} (w : Window x n l s) (d : drop x (n+l)=t) :
    drop x n=Rec.concat s l t := by
  funext i
  rw [Rec.concat]
  split
  · exact w _ (by assumption)
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (show l≤i by omega)
  rw [show l+z-l=z by omega,drop,←Nat.add_assoc]
  exact congrFun d z

theorem initialPart (p : Loaded x n b) : trace x (n+2932) 26=common :=
  (At.take (a:=common) (b:=remnant) p.signal).1

theorem install (p : Loaded x n (fire j b)) (h : drop (passes x 26) n=supply j b) :
    drop x n=script j b := by
  rw [unfoldScript]
  apply regroup p.shape
  have e := Repeat.before (passes x 26) (n+2932) 26
  rw [cancel,initialPart p,Rec.split (passes x 26),h,supply,Rec.tail,←fill_append] at e
  exact e

theorem advance (p : Loaded x n (fire j b)) (d : drop x n=script j b) :
    drop (passes x 345) (n+2932)=next j b := by
  rw [inverse,p.signal,Rec.split,d,unfoldScript,Rec.tail,Repeat.unpacked]

theorem view (j : Nat) (b : Bool) (i : Nat) (hi : i<2932) :
    supply j b i=program i := if_pos hi

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Latch.Stock
