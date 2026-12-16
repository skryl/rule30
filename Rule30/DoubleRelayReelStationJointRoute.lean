import Rule30.DoubleRelayReelStationJointPin

/-! The receiver sees literal equality at the pair of probes. In
contrast, the next register stores whether only the right probe
has been erased. Both effects come from a single return path. -/
namespace Rule30.DoubleRelay.Reel.Station.Joint
open HiddenTile HiddenTile.Holly.Home
open ForwardLoom.Braid
open CyclicScan.Twin (after combine)
open Feed (Stream restore)
open Routing.Op (LeftEq readied)
open Rule30.Packet (Has)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

def returned (a b : Bool) (x : Row) := run (edit a b x) 12074
def symbol (a b : Bool) : Siren.Quad :=
  if a=b then Siren.flag else (false,a,false,b)
def effect (a b : Bool) := if a && !b then idle else high

variable {x y : Row} {c h : Bool} {i : Nat} {f : Stream}

theorem launched (a b : Bool) (g : Prepared x y (c,true) c h) :
    Nine.Launched (Fir.view (run (edit a b x) 756) (-766)) 1027 (output a b)
      (Holly.batch Nine.land (landing h y)) := by
  have d := Nine.climbed (i:=output a b) (y:=Nine.arm 1027 (Holly.batch Nine.land (landing h y)))
    (sent a b g)
  have e : Fir.view (run (Fir.view (run (edit a b x) 116) (-126)) 640) (-640)=
      Fir.view (run (edit a b x) 756) (-766) := by
    funext j
    rw [Fir.view_run,←run_add,Fir.view,Fir.view,Fir.view]
    congr 1
    omega
  exact ⟨by decide,e ▸ d⟩

theorem landed (a b : Bool) (g : Prepared x y (c,true) c h) :
    Holly.Held (Fir.view (run (edit a b x) 12051) 14) (landing h y)
      (Nine.arrive (output a b)) := by
  let z := Fir.view (run (edit a b x) 756) (-766)
  have d := (launched a b g).receive
  have v := Nine.landed (x:=Nine.port z 1027) (y:=landing h y) (i:=output a b) ⟨d.1,d.2⟩
  have e : Recurrent.frame (Nine.port z 1027) 5=Fir.view (run (edit a b x) 12051) 14 := by
    funext j
    rw [Recurrent.frame,Nine.port.actual,Fir.view_run,←run_add]
    unfold z
    rw [Fir.view_run,←run_add,Fir.view,Fir.view,Fir.view]
    congr 1
    omega
  exact e ▸ v

private theorem content (a b : Bool)
    (d : Holly.Held (Fir.view x 14) y (Nine.arrive (output a b))) :
    Siren.get x=symbol a b := by
  have w := d.word
  have l : 10≤Holly.width (Nine.arrive (output a b)) := by cases a <;> cases b <;> decide
  have bits : let d := Holly.data (Nine.arrive (output a b))
      (d.testBit 6,d.testBit 7,d.testBit 8,d.testBit 9)=symbol a b := by
    cases a <;> cases b <;> decide +kernel
  rw [←bits]
  exact Prod.ext (w 6 (by omega)).symm (Prod.ext (w 7 (by omega)).symm
    (Prod.ext (w 8 (by omega)).symm (w 9 (by omega)).symm))

theorem receive (a b : Bool) (g : Prepared x y (c,true) c h) :
    Siren.get (run (edit a b x) 12051)=symbol a b := by
  exact content a b (landed a b g)

theorem xnor (a b : Bool) (g : Prepared x y (c,true) c h) :
    Siren.get (run (edit a b x) 12051)=Siren.flag ↔ a=b := by
  rw [receive a b g]
  cases a <;> cases b <;> decide

private theorem valid (a b : Bool) :
    4+2*8≤11+(Holly.width (Nine.arrive (output a b))+0) ∧
    ∀j : Fin 1, Relay.test down (Holly.width (Nine.arrive (output a b))) 4
      (Holly.data (Nine.arrive (output a b))) (Nand.middle (effect a b)) j.val=true := by
  cases a <;> cases b <;> decide +kernel

private theorem lower (a b : Bool) (g : Holly.Held x (down.load y) (Nine.arrive (output a b))) :
    LeftEq (after x 8 (-3)) y ∧ Has (after x 8 (-3)) 0 4 (Nand.middle (effect a b)) := by
  obtain ⟨d,l⟩ := readied downSafe g.base
  rw [show after x 8 (-3)=down.turn x from (CyclicScan.Twin.turn down x (-3) (by decide)).symm]
  exact ⟨l,Relay.act (k:=0) d g.word (valid a b).1 (valid a b).2⟩

theorem written (a b : Bool) (g : Live x f i (c,true) c) :
    Live (returned a b x) f (i+1) (a && !b,true) (f i) := by
  have w : Holly.Held (after (edit a b x) 12051 14) (landing (f i) (tape f (i+1)))
      (Nine.arrive (output a b)) := landed a b g.ready
  obtain ⟨l,d⟩ := lower a b (y:=(restore (f i)).load (tape f (i+1))) w
  have v := finished l d
  rw [combine,combine,show after (edit a b x) (12051+(8+15)) (14+(-3+ -11))=returned a b x by
    funext j;rw [CyclicScan.Twin.after,ForwardLoom.Braid.view,
      show (14:Int)+(-3+ -11)+j=j by omega];rfl,
    show Nand.update (effect a b)=(a && !b,true) by cases a <;> cases b <;> rfl] at v
  exact ⟨v.1,v.2⟩

theorem registers (a b : Bool) (g : Live x f i (c,true) c) :
    returned a b x 3=(a && !b) ∧ returned a b x 7=true ∧ returned a b x 4=f i ∧
      LeftEq (returned a b x) (run x period) := by
  have z := written a b g
  have r := z.data.read
  have v := Prod.mk.inj r.1
  exact ⟨v.1,v.2,r.2,z.west.trans g.next.west.symm⟩

end Rule30.DoubleRelay.Reel.Station.Joint
