import Rule30.DoubleRelayReelStationRefrainRoute

/-! Read all five cells for every input and command stream. Four bits
carry the flag and the fifth decides whether it reaches the receiver. -/
namespace Rule30.DoubleRelay.Reel.Station.Refrain
open HiddenTile HiddenTile.Holly.Home
open Rule30.Packet (Has)
open Plan.Packed (join)
open Siren (Quad flag controls tail spinSafe)
open Nand (Pair)
open Feed (Stream input)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def label (p : Pair) : Quad := if p.1 then flag else (false,false,true,true)
def header (p : Pair) := if p.1 then (if p.2 then 515 else 1443) else 3715
def wire (p : Pair) := if p.1 then (if p.2 then 19698436 else 9212676) else 5804804
private def data (p : Pair) : Two.Feedback.Control.Dense.Steps :=
  if p.1 then (if p.2 then [(10,"33313"),(10,"13333"),(12,"13333")]
    else [(11,"13333"),(11,"13333"),(12,"13333")])
  else [(12,"31333"),(11,"13333"),(12,"31333")]

private theorem tests (p : Pair) :
    Ivy.Bud.check 12 (header p) [327684,327684,327684] (data p)
      (Holly.width (phase p)) (Holly.data (phase p))=true ∧
    Stride.checkSteps (wire p) 25 31 (join 1 19 327684 (header p)) (Stride.parse "13")=true := by
  obtain ⟨a,b⟩ := p
  decide +revert +kernel

variable {x y : Row} {p : Pair} {c h : Bool} {i : Nat} {f : Stream}

theorem stream (g : Prepared x y p c h) : Has (run x 66) (-45) 25 (wire (input p c)) := by
  have safe : [327684,327684,327684].all Holly.guard=true := by simp [spinSafe]
  have a := Holly.route (y:=Holly.batch (controls 15) (tail (landing h y))) safe
    g.send (tests (input p c)).1
  have e : Recurrent.frame (CyclicScan.Twin.after x 23 (-12)) [327684,327684,327684].length=
      Fir.view (run x 62) (-30) := by
    funext j
    rw [Recurrent.frame,CyclicScan.Twin.after,show ForwardLoom.Braid.view=Fir.view by rfl,
      Fir.view_run,←run_add,Fir.view,Fir.view]
    simp only [List.length_cons,List.length_nil]
    congr 1
    omega
  rw [e] at a
  have z : Has (Fir.view (run x 62) (-30)) (-19) 19 327684 :=
    (Routing.Op.readied (Holly.shielded spinSafe) (y:=supply (landing h y)) a.base).1
  have q := Stride.sound (z.append a.word) (tests (input p c)).2
  intro j l
  rw [q j l,Fir.view_run,←run_add,Fir.view,show Stride.elapsed (Stride.parse "13")=4 by rfl]
  congr 1
  omega

private theorem shown (a : Has x (-45) 25 (wire p)) :
    packet x=label p ∧ listen x=(p.1 && p.2) := by
  have z (p : Pair) : ((wire p).testBit 17,(wire p).testBit 18,(wire p).testBit 19,
      (wire p).testBit 20)=label p ∧ (wire p).testBit 21=(p.1 && p.2) := by
    obtain ⟨u,v⟩ := p
    decide +revert +kernel
  rw [←(z p).1]
  exact ⟨Prod.ext (a 17 (by decide)).symm (Prod.ext (a 18 (by decide)).symm
    (Prod.ext (a 19 (by decide)).symm (a 20 (by decide)).symm)),(a 21 (by decide)).symm.trans (z p).2⟩

theorem read (g : Prepared x y p c h) :
    packet (run x 66)=label (input p c) ∧ listen (run x 66)=((input p c).1 && (input p c).2) :=
  shown (stream g)

theorem delivery (g : Prepared x y p c h) :
    Siren.get (run x 12205)=flag ↔ packet (run x 66)=flag ∧ listen (run x 66)=true := by
  rw [Siren.receiver g,(read g).1,(read g).2]
  exact (by decide +kernel : ∀a b : Bool,Siren.arrived (a,b)=flag ↔
    label (a,b)=flag ∧ (a && b)=true) _ _

theorem detector (g : Live x f i p c) (t : Nat) :
    watch x t ↔ ∃k,t=moment k ∧ packet (run x (period*k+66))=flag ∧
      listen (run x (period*k+66))=true := by
  rw [Siren.receipt g]
  apply exists_congr
  intro k
  rw [run_add,run_add x (period*k) 66,delivery (g.again k).ready]

end Rule30.DoubleRelay.Reel.Station.Refrain
