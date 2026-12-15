import Rule30.TwoReachMonitorWide

/-!
The extended register protects the entire eight-site neighborhood
and one more site at every physical tick. Each stored plan certifies
the right boundary independently of all unknown cells to the right.
-/
namespace Rule30.Two.Reach.Monitor.Wide
open Feedback.Five
open Recurrent Packet Plan.Packed Stride
variable {x y z : Row} {s : State} {a b : Bool}

private def plan (b : Bool) (s : State) (j : Fin 39) := Stride.parse (
  match b,s.val,j.val with
  | false,3,28 => "3333133333"
  | false,3,29 => "33331333133"
  | true,2,30 => "3333333333"
  | false,3,32 => "333313333331"
  | false,3,33 => "3333133333311"
  | false,3,34 => "333313333333"
  | false,3,36 => "33331333333113"
  | true,2,37 => "3333333313333"
  | _,_,_ => [
    "","1","11","3","13","131","33","331","3311","333",
    "3331","33311","3333","33331","331313","33333","333331","3333311",
    "333333","3333313","33333131","3333333","33333331","333331313",
    "33333333","333333313","3333333131","333333333","3333333313","33333333131",
    "331333331313","33333333133","333333331313","33333333333","333333333313",
    "3333333313133","33333333131331","3331333333333","33333333131333"][j.val]!)

set_option maxHeartbeats 16000000 in
private theorem guards (s : State) (a b : Bool) (j : Fin 39) :
    let v := initial b (word a s)
    elapsed (plan b s j)=j.val ∧
      checkSteps (evolve v j.val) (66-j.val-6*j.val/13) 68 v (plan b s j)=true := by
  decide +revert +kernel

private theorem center (h : Has x (-57) 68 (initial b (word a s))) (j : Fin 39) :
    Has (run x j.val) (-57+j.val) (66-j.val-6*j.val/13)
      (evolve (initial b (word a s)) j.val) := by
  have f := Stride.sound h (guards s a b j).2
  rwa [(guards s a b j).1] at f

theorem forced (h : Held x (slot b y) s) (g : Has x 0 11 (word a s))
    (e : ∀ i : Int, i<11 → x i=z i)
    (j : Nat) (hj : j<39) (i : Int) (hi : i<9-↑(6*j/13)) :
    run x j i=run z j i := by
  have u : Has x (-57) 68 (initial b (word a s)) := (Front.packed h).append g
  have v : Has z (-57) 68 (initial b (word a s)) := fun k l => (u k l).trans (e _ (by omega))
  exact Front.retained (w:=9) (by decide) (initial b (word a s)) (fun i l => e i (by omega))
    (center u) (center v) j hj i hi

end Rule30.Two.Reach.Monitor.Wide
