import Rule30.TagRelayApexBraidPortCode
import Rule30.TagRelayApexSupport

/-! The two controls are raw sites 162 and 158 on one row.
They can be installed literally with every other site fixed,
or taken as they arrive from an earlier eastbound flight. -/
namespace Rule30.TagRelay.Apex.Braid.Port
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Rule30.Packet (Has)
open Fir (view)
open Routing.Op (LeftEq)
open Ruler (frame)

def issue (y : Row) := route plate 1037 y
def port (x : Row) := view (run x 12532) 156
def target (y : Row) := Direct.install 346 502 patch edges y
def Dock (x y : Row) (a b : Bool) :=
  LeftEq (view x 156) (target y) ∧ Has x 156 7 (size a b)
def seed (y east : Row) (a b : Bool) : Row := fun j =>
  if j<156 then target y (j-156)
  else if j<163 then (size a b).testBit (j-156).toNat
  else east (j-163)

variable {x y : Row} {i : Nibble} {a b : Bool}

theorem arrival (g : Ready x (issue y) i) :
    LeftEq (port x) (target y) := by
  have a := (routed (r:=plate) (n:=1037) (y:=y) g (by decide)).sent
  have q := (launch (y:=plate.arm plan west 1037 y) g).1
  have v := (Receiver.prepared a q (by decide) aligned).2
  have z (j : Int) : plan.port (start x) 1037 plate.width j=port x (j-502) := by
    rw [Transit.Plan.port,view,frame,start,Fir.view_run,view,←run_add,port,view]
    change run x (662+11870) (-645+(-11069-502+j+11870))=run x 12532 (156+(j-502))
    congr 1;omega
  intro j h
  rw [target,Direct.install]
  split
  · have e := Receiver.install a q (by decide) (j+502)
      (by change j+502<↑(502:Nat)-2;omega)
    rw [z,Int.add_sub_cancel,Receiver.panel,if_pos (by omega)] at e
    rw [e,Receiver.bottom,Restart.under,Restart.under]
    change Restart.rewind _ _ _ (fun k => y (-346+(346-↑k-1))) _ =
      Restart.rewind _ _ _ (fun k => y (156+(-156-↑k-1))) _
    simp only [show ∀k : Nat,(-346:Int)+(346-↑k-1)=156+(-156-↑k-1) by intro;omega]
    rw [show plate.ticks=346 by rfl,show plate.clock=(fun r => edges >>> (2*r)) by rfl,
      show (↑(346:Nat)-↑(346:Nat)-(j+502)-1:Int)=↑(346:Nat)-↑(502:Nat)-↑(346:Nat)-j-1 by omega]
  have e := v (j+502).toNat (by change _<502;omega)
  rw [Int.zero_add,z,show (↑(j+502).toNat:Int)-502=j by omega] at e
  exact e.symm

theorem seeded (y east : Row) (a b : Bool) : Dock (seed y east a b) y a b := by
  constructor
  · intro j l
    rw [view,seed,if_pos (by omega),show (156:Int)+j-156=j by omega]
  intro j l
  rw [seed,if_neg (by omega),if_pos (by omega),show ((156:Int)+↑j-156).toNat=j by omega]

theorem independent (y east : Row) (a b c d : Bool) (j : Int) :
    seed y east a b j≠seed y east c d j ↔ (j=162 ∧ a≠c) ∨ (j=158 ∧ b≠d) := by
  by_cases lo : j<156
  · simp [seed,lo,show j≠162 by omega,show j≠158 by omega]
  by_cases hi : j<163
  · rw [seed,seed,if_neg lo,if_neg lo,if_pos hi,if_pos hi]
    have v : ∀a b c d : Bool,∀k : Fin 7,
        (size a b).testBit k.val≠(size c d).testBit k.val ↔
          (k.val=6 ∧ a≠c) ∨ (k.val=2 ∧ b≠d) := by decide +kernel
    have e := v a b c d ⟨(j-156).toNat,by omega⟩
    simpa only [show (j-156).toNat=6 ↔ j=162 by omega,
      show (j-156).toNat=2 ↔ j=158 by omega] using e
  simp [seed,lo,hi,show j≠162 by omega,show j≠158 by omega]

theorem Dock.controls (h : Dock x y a b) : x 162=a ∧ x 158=b := by
  have e : ∀a b : Bool,(size a b).testBit 6=a ∧ (size a b).testBit 2=b := by decide +kernel
  exact ⟨(h.2 6 (by decide)).symm.trans (e a b).1,(h.2 2 (by decide)).symm.trans (e a b).2⟩

theorem Dock.send (h : Dock x y a b) : Ready (run x 346) y (value a b) := by
  have v : Has (view x 156) 0 7 (size a b) := by simpa [Has,view] using h.2
  obtain ⟨_,u,r⟩ := checked a b
  have q : Ready (view (run (view x 156) 346) (-156)) y (value a b) :=
    Direct.transmit (t:=346) (w:=502) (z:=patch) (c:=edges)
      (width:=7) (input:=size a b)
      (extent:=HiddenTile.Holly.Home.Sixteen.span (value a b))
      (output:=HiddenTile.Holly.Home.Sixteen.code (value a b)) ⟨h.1,v⟩ u r
  have e : view (run (view x 156) 346) (-156)=run x 346 := by
    funext j
    rw [Fir.view_run,view,view,show (156:Int)+(-156+j)=j by omega]
  rwa [e] at q

theorem generated (g : Ready x (issue y) i)
    (p : Has (run x 12532) 156 7 (size a b)) :
    Ready (run x 12878) y (value a b) := by
  have h : Dock (run x 12532) y a b := ⟨arrival g,p⟩
  simpa only [←run_add] using h.send

end Rule30.TagRelay.Apex.Braid.Port
