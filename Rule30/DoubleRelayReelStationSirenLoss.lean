import Rule30.DoubleRelayReelStationSiren

/-! Clearing one of the two transmitted ones changes the returning
phase. The single affected cell lies in the moving data, well after
the NAND contact. The complete unused western program survives. -/
namespace Rule30.DoubleRelay.Reel.Station.Siren
open HiddenTile HiddenTile.Holly.Home
open Ivy.Bud (Stored)
open Recurrent (toggle frame)
open Rule30.Packet (Has evolve)
open Plan.Packed (join)
open Routing.Op (readied)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def damage (x : Row) := toggle (run x 102) (-43)
def remnant : Quad := (false,false,true,false)

variable {x y : Row} {h : Bool}

theorem only (x : Row) (j : Int) : damage x j≠run x 102 j ↔ j= -43 :=
  Recurrent.toggle_one _ _ _

theorem erased (g : Prepared x y high true h) :
    send (run x 102)=flag ∧ send (damage x)=remnant := by
  have a : send (run x 102)=flag := sender g
  refine ⟨a,?_⟩
  have e : ∀z : Row,send z=flag → send (toggle z (-43))=remnant := by
    intro z b
    simp [send,flag] at b
    simp [send,remnant,toggle,b]
  exact e _ a

private theorem strip (g : Prepared x y high true h) :
    Has (run x 102) (-66) 28 852672519 := raw g

private theorem changed (g : Prepared x y high true h) :
    Has (damage x) (-66) 28 844283911 :=
  Recurrent.changed (strip g) 23

private theorem rim (g : Prepared x y high true h) :
    run (damage x) 12 (-55)=run (run x 102) 12 (-55) := by
  let b := run x 102 (-67)
  have a : Has (run x 102) (-67) 1 b.toNat := by
    intro j l
    rw [show j=0 by omega]
    exact (by decide : ∀c : Bool,c.toNat.testBit 0=c) _
  have c : Has (damage x) (-67) 1 b.toNat := by
    intro j l
    rw [a j l]
    exact (if_neg (show -67+(j:Int)≠ -43 by omega) : damage x _=_).symm
  have d := (a.append (strip g)).after (m:=1) 12 (by decide) 0 (by decide)
  have e := (c.append (changed g)).after (m:=1) 12 (by decide) 0 (by decide)
  have bit (b : Bool) :
      (evolve (join 1 1 b.toNat 844283911) 12).testBit 0=
      (evolve (join 1 1 b.toNat 852672519) 12).testBit 0 := by cases b <;> decide +kernel
  exact e.symm.trans ((bit b).trans d)

private theorem fixed (g : Prepared x y high true h) (j : Int) (l : j< -54) :
    run (damage x) 12 j=run (run x 102) 12 j := by
  by_cases d : j= -55
  · rw [d,rim g]
  apply light_cone
  intro i _ u
  exact if_neg (by omega)

private theorem turn (g : Prepared x y high true h) :
    Stored (Fir.view (run (damage x) 12) (-54)) (Holly.batch (controls 11) (tail (landing h y)))
      11 352 := by
  have a := (readied (Holly.shielded spinSafe)
    (y:=Holly.batch (controls 11) (tail (landing h y))) (tone g).base).2
  constructor
  · intro j l
    have e : run (Fir.view (run x 101) (-48)) 13 (j+13-19)=
        Holly.batch (controls 11) (tail (landing h y)) j := a _ l
    rw [Fir.view_run,←run_add,Fir.view] at e
    rw [Fir.view,fixed g _ (by omega),←run_add,show -54+j= -48+(j+13-19) by omega]
    exact e
  have test : Stride.checkSteps 352 11 28 844283911 (Stride.parse "3333")=true := by decide +kernel
  have w := Stride.sound (changed g) test
  intro j l
  rw [w _ l,Fir.view,show Stride.elapsed (Stride.parse "3333")=12 by rfl]
  congr 1
  omega

private def path : Two.Feedback.Control.Dense.Steps := [
  (11,"13333"),(12,"13333"),(12,"13333"),(11,"13333"),(12,"31333"),(13,"33133"),
  (13,"13333"),(16,"13333"),(18,"33331"),(20,"31333"),(22,"13333"),(23,"13333")]

theorem guards (n : Nat) : (controls n).all Holly.guard=true := by
  have a := Nine.outgoing
  rw [Nine.send,List.all_append,Bool.and_eq_true] at a
  induction n with
  | zero => exact a.2
  | succ n ih =>
    change (Holly.guard 327684 && (controls n).all Holly.guard)=true
    rw [spinSafe,ih]
    rfl

theorem certificate :
    Ivy.Bud.check (Nine.length 6) (Nine.stem 6) (controls 11) path 11 352=true := by
  decide +kernel

theorem diverted (g : Prepared x y high true h) :
    Stored (Fir.view (run (damage x) 168) (-126)) (tail (landing h y)) (Nine.length 6) (Nine.stem 6) := by
  have a := Holly.route (guards 11) (turn g) certificate
  have e : frame (Fir.view (run (damage x) 12) (-54)) (controls 11).length=
      Fir.view (run (damage x) 168) (-126) := by
    funext j
    rw [frame,Fir.view_run,←run_add,Fir.view,Fir.view,show (controls 11).length=12 by rfl]
    congr 1
    omega
  rwa [e] at a

theorem launched (g : Prepared x y high true h) :
    Nine.Launched (Fir.view (run (damage x) 808) (-766)) 1027 6 (Holly.batch Nine.land (landing h y)) := by
  have a := Nine.climbed (i:=6) (y:=Nine.arm 1027 (Holly.batch Nine.land (landing h y))) (diverted g)
  have e : Fir.view (run (Fir.view (run (damage x) 168) (-126)) 640) (-640)=
      Fir.view (run (damage x) 808) (-766) := by
    funext j
    rw [Fir.view_run,←run_add,Fir.view,Fir.view,Fir.view]
    congr 1
    omega
  exact ⟨by decide,e ▸ a⟩

end Rule30.DoubleRelay.Reel.Station.Siren
