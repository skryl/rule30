import Rule30.TagRelayApexConjoinPortCode
import Rule30.TagRelayApexSupport

/-! The two controls are raw sites 110 and 111 on one row.
They can be installed literally with every other site fixed,
or taken as they arrive from an earlier eastbound flight. -/
namespace Rule30.TagRelay.Apex.Conjoin.Port
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Rule30.Packet (Has)
open Fir (view)
open Routing.Op (LeftEq)
open Ruler (frame)

def issue (y : Row) := route plate 987 y
def port (x : Row) := view (run x 12032) 106
def target (y : Row) := Direct.install 234 340 patch edges y
def Dock (x y : Row) (a b : Bool) :=
  LeftEq (view x 106) (target y) ∧ Has x 106 8 (size a b)
def seed (y east : Row) (a b : Bool) : Row := fun j =>
  if j<106 then target y (j-106)
  else if j<114 then (size a b).testBit (j-106).toNat
  else east (j-114)

variable {x y : Row} {i : Nibble} {a b : Bool}

theorem arrival (g : Ready x (issue y) i) :
    LeftEq (port x) (target y) := by
  have a := (routed (r:=plate) (n:=987) (y:=y) g (by decide)).sent
  have q := (launch (y:=plate.arm plan west 987 y) g).1
  have v := (Receiver.prepared a q (by decide) aligned).2
  have z (j : Int) : plan.port (start x) 987 plate.width j=port x (j-340) := by
    rw [Transit.Plan.port,view,frame,start,Fir.view_run,view,←run_add,port,view]
    change run x (662+11370) (-645+(-10619-340+j+11370))=run x 12032 (106+(j-340))
    congr 1;omega
  intro j h
  rw [target,Direct.install]
  split
  · have e := Receiver.install a q (by decide) (j+340)
      (by change j+340<↑(340:Nat)-2;omega)
    rw [z,Int.add_sub_cancel,Receiver.panel,if_pos (by omega)] at e
    rw [e,Receiver.bottom,Restart.under,Restart.under]
    change Restart.rewind _ _ _ (fun k => y (-234+(234-↑k-1))) _ =
      Restart.rewind _ _ _ (fun k => y (106+(-106-↑k-1))) _
    simp only [show ∀k : Nat,(-234:Int)+(234-↑k-1)=106+(-106-↑k-1) by intro;omega]
    rw [show plate.ticks=234 by rfl,show plate.clock=(fun r => edges >>> (2*r)) by rfl,
      show (↑(234:Nat)-↑(234:Nat)-(j+340)-1:Int)=↑(234:Nat)-↑(340:Nat)-↑(234:Nat)-j-1 by omega]
  have e := v (j+340).toNat (by change _<340;omega)
  rw [Int.zero_add,z,show (↑(j+340).toNat:Int)-340=j by omega] at e
  exact e.symm

theorem seeded (y east : Row) (a b : Bool) : Dock (seed y east a b) y a b := by
  constructor
  · intro j l
    rw [view,seed,if_pos (by omega),show (106:Int)+j-106=j by omega]
  intro j l
  rw [seed,if_neg (by omega),if_pos (by omega),show ((106:Int)+↑j-106).toNat=j by omega]

theorem independent (y east : Row) (a b c d : Bool) (j : Int) :
    seed y east a b j≠seed y east c d j ↔ (j=110 ∧ a≠c) ∨ (j=111 ∧ b≠d) := by
  by_cases lo : j<106
  · simp [seed,lo,show j≠110 by omega,show j≠111 by omega]
  by_cases hi : j<114
  · rw [seed,seed,if_neg lo,if_neg lo,if_pos hi,if_pos hi]
    have v : ∀a b c d : Bool,∀k : Fin 8,
        (size a b).testBit k.val≠(size c d).testBit k.val ↔
          (k.val=4 ∧ a≠c) ∨ (k.val=5 ∧ b≠d) := by decide +kernel
    have e := v a b c d ⟨(j-106).toNat,by omega⟩
    simpa only [show (j-106).toNat=4 ↔ j=110 by omega,
      show (j-106).toNat=5 ↔ j=111 by omega] using e
  simp [seed,lo,hi,show j≠110 by omega,show j≠111 by omega]

theorem Dock.controls (h : Dock x y a b) : x 110=a ∧ x 111=b := by
  have e : ∀a b : Bool,(size a b).testBit 4=a ∧ (size a b).testBit 5=b := by decide +kernel
  exact ⟨(h.2 4 (by decide)).symm.trans (e a b).1,(h.2 5 (by decide)).symm.trans (e a b).2⟩

theorem Dock.send (h : Dock x y a b) : Ready (run x 234) y (value a b) := by
  have v : Has (view x 106) 0 8 (size a b) := by simpa [Has,view] using h.2
  obtain ⟨_,u,r⟩ := checked a b
  have q : Ready (view (run (view x 106) 234) (-106)) y (value a b) :=
    Direct.transmit (t:=234) (w:=340) (z:=patch) (c:=edges)
      (width:=8) (input:=size a b)
      (extent:=HiddenTile.Holly.Home.Sixteen.span (value a b))
      (output:=HiddenTile.Holly.Home.Sixteen.code (value a b)) ⟨h.1,v⟩ u r
  have e : view (run (view x 106) 234) (-106)=run x 234 := by
    funext j
    rw [Fir.view_run,view,view,show (106:Int)+(-106+j)=j by omega]
  rwa [e] at q

theorem generated (g : Ready x (issue y) i)
    (p : Has (run x 12032) 106 8 (size a b)) :
    Ready (run x 12266) y (value a b) := by
  have h : Dock (run x 12032) y a b := ⟨arrival g,p⟩
  simpa only [←run_add] using h.send

end Rule30.TagRelay.Apex.Conjoin.Port
