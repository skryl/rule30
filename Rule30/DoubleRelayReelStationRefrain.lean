import Rule30.DoubleRelayReelStationSirenRepeat

/-! Two launch classes generate the same four adjacent sites 0110.
Their next cell differs. The first transmission is silent, and the
received pair enables the second without changing a command. -/
namespace Rule30.DoubleRelay.Reel.Station.Refrain
open HiddenTile HiddenTile.Holly.Home
open Ivy.Bud (Stored)
open Routing.Op (Pins readied)
open Rule30.Packet (Has evolve)
open Plan.Packed (join)
open Siren (Quad flag controls tail spinSafe)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

def packet (x : Row) : Quad := (x (-28),x (-27),x (-26),x (-25))
def listen (x : Row) := x (-24)
def launch (b : Bool) := if b then 11907 else 515
def reach (b : Bool) := if b then 14 else 10
def extension (b : Bool) := if b then 16 else 12
def stored (b : Bool) := if b then 33283 else 1443
def length (b : Bool) := if b then 29 else 25
def bits (b : Bool) := if b then 288133892 else 9212676
def supply (y : Row) := Holly.batch (controls 14) (tail y)

private def model : Row := fun j => (103877366422:Nat).testBit (j+38).toNat

private theorem present : Nand.gate.Present model := by
  have e : ∀j : Fin 15,(12383:Nat).testBit j.val=(103877366422:Nat).testBit (23+j.val) :=
    by decide +kernel
  intro j l
  change j<15 at l
  rw [model,show (-(Nand.gate.width:Int)+j+38).toNat=23+j by change (-(15:Int)+j+38).toNat=_;omega]
  exact e ⟨j,l⟩

private theorem preset (y : Row) : Pins (Nand.gate.turn model) 23 (up.load y) := by
  have z : Has model (-38) 45 103877366422 := by
    intro j l
    rw [model,show ((-38:Int)+j+38).toNat=j by omega]
  have a := (z.after (m:=23) 11 (by decide)).replace (b:=3547574) (Nat.le_refl _) (by decide)
  have b : Has (up.load y) (-23) 23 3547574 := (Routing.Op.ready upSafe _).1
  intro j l h
  let i := (j+23).toNat
  have q : i<23 := by unfold i;omega
  have w := (a i q).symm.trans (b i q)
  rw [show (-38:Int)+↑(11:Nat)+i=j+11-15 by unfold i;omega,
      show (-23:Int)+i=j by unfold i;omega] at w
  exact w

variable {x y : Row} {b c h : Bool} {p : Nand.Pair}

theorem key (g : Prepared x y p c h) : Has x (-35) 35 798151318 := by
  have q := Feed.prepare (y:=up.load (route h y)) g.base g.data
  have z := readied Nand.safe q
  have a : Pins (Nand.gate.turn (Feed.aligned x)) 23 (Nand.gate.turn model) := by
    intro j l u
    exact (z.2 _ u).trans (preset (route h y) _ l u).symm
  have d := Routing.Op.recover Nand.safe z.1 present a
  have same : ∀j : Fin 35,(798151318:Nat).testBit j.val=(103877366422:Nat).testBit j.val :=
    by decide +kernel
  intro j l
  have w := d (-38+j) (by change -(↑(15+23:Nat):Int)≤_;omega) (by omega)
  rw [Feed.aligned,model,show ((-38:Int)+j+38).toNat=j by omega,
    show (-38:Int)+j-(-3)= -35+j by omega] at w
  exact (same ⟨j,l⟩).trans w.symm

private def paths (b : Bool) : Two.Feedback.Control.Dense.Steps :=
  if b then [(15,"31333"),(13,"13333"),(16,"13333")]
  else [(11,"13333"),(11,"13333"),(12,"13333")]

private theorem pre (b : Bool) :
    Stride.checkSteps (launch b) (reach b) 43
      (join 1 35 798151318 (Feed.row (true,b) true))
      (Stride.parse (if b then "333331313" else "131333333"))=true :=
  by cases b <;> decide +kernel

private theorem travel (b : Bool) :
    Ivy.Bud.check (extension b) (stored b) [327684,327684,327684]
      (paths b) (reach b) (launch b)=true := by cases b <;> decide +kernel

private theorem last (b : Bool) :
    Stride.checkSteps (bits b) (length b) (19+extension b)
      (join 1 19 327684 (stored b)) (Stride.parse "13")=true := by cases b <;> decide +kernel

theorem carried (g : Prepared x y (true,b) true h) :
    Stored (Fir.view (run x 62) (-30)) (Holly.batch (controls 15) (tail (landing h y)))
      (extension b) (stored b) := by
  have z : Stored (Fir.view (run x 23) (-12)) (route h y) (reach b) (launch b) := by
    refine ⟨g.send.base,?_⟩
    have a := Stride.sound ((key g).append g.data) (pre b)
    rw [show Stride.elapsed (Stride.parse (if b then "333331313" else "131333333"))=23 by
      cases b <;> rfl] at a
    intro j l
    rw [a j l,Fir.view]
    congr 1
    omega
  have safe : [327684,327684,327684].all Holly.guard=true := by simp [spinSafe]
  have a := Holly.route (y:=Holly.batch (controls 15) (tail (landing h y))) safe z (travel b)
  have e : Recurrent.frame (Fir.view (run x 23) (-12)) [327684,327684,327684].length=
      Fir.view (run x 62) (-30) := by
    funext j
    rw [Recurrent.frame,Fir.view_run,←run_add,Fir.view,Fir.view]
    simp only [List.length_cons,List.length_nil]
    congr 1
    omega
  rwa [e] at a

theorem raw (g : Prepared x y (true,b) true h) : Has (run x 66) (-45) (length b) (bits b) := by
  have a := carried g
  have z : Has (Fir.view (run x 62) (-30)) (-19) 19 327684 :=
    (readied (Holly.shielded spinSafe) (y:=supply (landing h y)) a.base).1
  have q := Stride.sound (z.append a.word) (last b)
  intro j l
  rw [q j l,Fir.view_run,←run_add,Fir.view,show Stride.elapsed (Stride.parse "13")=4 by rfl]
  congr 1
  omega

private theorem fixed (z : Has x (-45) (length b) (bits b)) :
    packet x=flag ∧ listen x=b := by
  have l : 22≤length b := by cases b <;> decide
  have a : ∀b : Bool,((bits b).testBit 17,(bits b).testBit 18,(bits b).testBit 19,
      (bits b).testBit 20)=flag ∧ (bits b).testBit 21=b := by decide +kernel
  rw [←(a b).1]
  exact ⟨Prod.ext (z 17 (by omega)).symm (Prod.ext (z 18 (by omega)).symm
    (Prod.ext (z 19 (by omega)).symm (z 20 (by omega)).symm)),(z 21 (by omega)).symm.trans (a b).2⟩

theorem offer (g : Prepared x y (true,b) true h) :
    packet (run x 66)=flag ∧ listen (run x 66)=b := fixed (raw g)

end Rule30.DoubleRelay.Reel.Station.Refrain
