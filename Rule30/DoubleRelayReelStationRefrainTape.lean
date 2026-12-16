import Rule30.DoubleRelayReelStationRefrainHead

/-! Five consecutive compact source queues occur on contiguous raw
windows. The fourth and fifth are observations within the moving field.
Use the separate veto theorems for causal tests of the first three. -/
namespace Rule30.DoubleRelay.Reel.Station.Refrain
open HiddenTile HiddenTile.Holly.Home
open Ivy.Bud (Stored)
open Routing.Op (readied)
open Rule30.Packet (Has evolve)
open Plan.Packed (join)
open Siren (controls tail spinSafe)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

def window (x : Row) (j : Int) (n : Nat) := (List.range n).map (fun k : Nat => x (j+k))
def digits (n v : Nat) := (List.range n).map (fun k => v.testBit k)
def firstWord (x : Row) := window (run x 66) (-28) 4
def middleWord (x : Row) := window (run x 12213) 11 3
def added (x : Row) := window (run x 12294) (-30) 6
def doubled (x : Row) := window (run x 12304) (-34) 9
def ready (x : Row) := window (run x 12322) (-41) 8

variable {x y : Row} {h a : Bool} {n m v : Nat} {i : Int}

theorem part (g : Has x i n v) (k : Nat) (l : k+m≤n) :
    window x (i+k) m=digits m (v >>> k) := by
  apply List.map_congr_left
  intro j u
  have b := List.mem_range.mp u
  rw [Nat.testBit_shiftRight,g _ (by omega),Int.natCast_add,Int.add_assoc]

theorem relay (g : Live x flow 0 (a,false) true) :
    run x 66 (-27)=a ∧ run x 12213 11=a ∧ run x period 7=a ∧
    listen (run x (period+66))=a := by
  have r := (feedback g).2.2
  have v := (feedback g).1
  have w : run x 66 (-27)=a := by
    have d := congrArg (fun u : Siren.Quad => u.2.1) v
    cases a <;> exact d
  have d : Has (Fir.view (run x 12213) 11) 0 4 (Nand.middle (a,false)) := g.ready.receive.2
  have b : ∀u : Bool,(Nand.middle (u,false)).testBit 0=u := by decide
  exact ⟨w,(d 0 (by decide)).symm.trans (b a),r.1,r.2.2.trans r.1⟩

private theorem fourth (g : Prepared x y high true h) :
    Stored (Fir.view (run x 75) (-36)) (supply (landing h y)) 16 53600 := by
  have a := (readied (Holly.shielded spinSafe) (y:=supply (landing h y)) (carried g).base).2
  constructor
  · intro j l
    have e : run (Fir.view (run x 62) (-30)) 13 (j+13-19)=supply (landing h y) j := a _ l
    rw [Fir.view_run,←run_add,Fir.view,show -30+(j+13-19)= -36+j by omega] at e
    exact e
  have t : Stride.checkSteps 53600 16 29 288133892 (Stride.parse "13131")=true := by decide +kernel
  have d : Has (run x 66) (-45) 29 288133892 := raw g
  have z := Stride.sound d t
  intro j l
  rw [z j l,←run_add,Fir.view,show Stride.elapsed (Stride.parse "13131")=9 by rfl]
  congr 1
  omega

private theorem tailFour (g : Prepared x y high true h) :
    Has (run x 76) (-54) 33 23299801095 := by
  have w := fourth g
  have z : Has (Fir.view (run x 75) (-36)) (-19) 19 327684 :=
    (readied (Holly.shielded spinSafe) (y:=Holly.batch (controls 13) (tail (landing h y))) w.base).1
  have d := (z.append w.word).after (m:=33) 1 (by decide)
  rw [Fir.view_run,←run_add] at d
  intro j l
  rw [show 23299801095=evolve (join 1 19 327684 53600) 1 by decide,d _ l,Fir.view]
  congr 1
  omega

private theorem tailFive (g : Prepared x y high true h) :
    Has (run x 94) (-55) 28 161059124 := by
  have t : Ivy.Bud.check 16 41432 [327684] [(16,"33331")] 16 53600=true := by decide +kernel
  have a := Holly.route (y:=Holly.batch (controls 13) (tail (landing h y)))
    (by simp [spinSafe]) (fourth g) t
  have e : Recurrent.frame (Fir.view (run x 75) (-36)) [327684].length=Fir.view (run x 88) (-42) := by
    funext j
    rw [Recurrent.frame,Fir.view_run,←run_add,Fir.view,Fir.view]
    simp only [List.length_cons,List.length_nil]
    congr 1
    omega
  rw [e] at a
  have z : Has (Fir.view (run x 88) (-42)) (-19) 19 327684 :=
    (readied (Holly.shielded spinSafe) (y:=Holly.batch (controls 12) (tail (landing h y))) a.base).1
  have v : Stride.checkSteps 161059124 28 35 (join 1 19 327684 41432) (Stride.parse "33")=true :=
    by decide +kernel
  have w := Stride.sound (z.append a.word) v
  intro j l
  rw [w _ l,Fir.view_run,←run_add,Fir.view,show Stride.elapsed (Stride.parse "33")=6 by rfl]
  congr 1
  omega

theorem words (g : Live x flow 0 idle true) :
    firstWord x=digits 4 6 ∧ middleWord x=digits 3 3 ∧ added x=digits 6 25 ∧
      doubled x=digits 9 204 ∧ ready x=digits 8 102 := by
  have d : Has (run x 12213) 11 4 11 := by
    have s : Has (Fir.view (run x 12213) 11) 0 4 11 := g.ready.receive.2
    intro j l
    rw [s j l,Fir.view,Int.zero_add]
  have v := (firstReturn g).ready
  have r := raw v
  have q := tailFour v
  have z := tailFive v
  rw [←run_add] at r q z
  exact ⟨part (m:=4) (raw g.ready) 17 (by decide),part (m:=3) d 0 (by decide),
    part (m:=6) r 15 (by decide),part (m:=9) q 20 (by decide),part (m:=8) z 14 (by decide)⟩

end Rule30.DoubleRelay.Reel.Station.Refrain
