import Rule30.TrackChimeGateCode

/-! One fixed stationary gate with a live phase-five input. -/
namespace Rule30.TrackChime.Gate
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Rule30.Packet (Has)
open Fir (view)
open Routing.Op (LeftEq)
open Ruler (frame)

def period := 13054
def issue (y : Row) := route plate 1041 y
def port (x : Row) := view (run x 12572) 160
def read (p : Row) := Eye.logic (p 2) (p 3) (p 4)
def sample (x : Row) := read (port x)
def target (y : Row) := Direct.install 482 642 patch edges y
variable {x y p : Row} {i : Nibble}

theorem same {j : Int} (l : j<0) (h : ∀k : Int,j+13054≤k → k<0 → x k=y k) :
    issue x j=issue y j := by
  apply route_same plate 1041 l
  intro u a q
  exact h _ (by change j+3043+9*↑(1041:Nat)+↑(642:Nat)≤u at a;omega) q

theorem arrival (g : Ready x (issue y) i) :
    LeftEq (port x) (target y) := by
  have a := (routed (r:=plate) (n:=1041) (y:=y) g (by decide)).sent
  have q := (launch (y:=plate.arm plan west 1041 y) g).1
  have v := (Receiver.prepared a q (by decide) aligned).2
  have z (j : Int) : plan.port (start x) 1041 plate.width j=port x (j-642) := by
    rw [Transit.Plan.port,view,frame,start,Fir.view_run,view,←run_add,port,view]
    change run x (662+11910) (-645+(-11105-642+j+11910))=run x 12572 (160+(j-642))
    congr 1;omega
  intro j h
  rw [target,Direct.install]
  split
  · have e := Receiver.install a q (by decide) (j+642)
      (by change j+642<↑(642:Nat)-2;omega)
    rw [z,Int.add_sub_cancel,Receiver.panel,if_pos (by omega)] at e
    rw [e,Receiver.bottom,Restart.under,Restart.under]
    change Restart.rewind _ _ _ (fun k => y (-482+(482-↑k-1))) _ =
      Restart.rewind _ _ _ (fun k => y (160+(-160-↑k-1))) _
    simp only [show ∀k : Nat,(-482:Int)+(482-↑k-1)=160+(-160-↑k-1) by intro;omega]
    rw [show plate.ticks=482 by rfl,show plate.clock=(fun r => edges >>> (2*r)) by rfl,
      show (↑(482:Nat)-↑(482:Nat)-(j+642)-1:Int)=↑(482:Nat)-↑(642:Nat)-↑(482:Nat)-j-1 by omega]
  have e := v (j+642).toNat (by change _<642;omega)
  rw [Int.zero_add,z,show (↑(j+642).toNat:Int)-642=j by omega] at e
  exact e.symm

private theorem atRail (x : Row) (k : Nat) :
    frame (start x) (plan.date 1041) (plan.rail 1041+↑k)=port x (0+↑k) := by
  rw [frame,start,Fir.view_run,view,←run_add,port,view]
  change run x (662+11910) (-645+(-11105+↑k+11910))=run x 12572 (160+(0+↑k))
  congr 1;omega

theorem header (g : Ready x (issue y) 5) : Has (port x) 0 2 2 := by
  have a := (routed (r:=plate) (n:=1041) (y:=y) g (by decide)).sent
  have d : plan.offset 5=0 := rfl
  intro k l
  rw [←atRail]
  have e := a.last (j:=plan.rail 1041+↑k) (by omega) (by omega)
  rw [d,Nat.mul_zero,Nat.add_zero] at e
  rw [e]
  exact (by decide +kernel : ∀v : Fin 2,(2:Nat).testBit v.val=
    if plan.rail 1041+↑v.val=plan.rail 1041+2*↑(0:Nat) then false else
      Rotor.Front.Pair.Compass.stock (plan.phase+plan.date 1041) (plan.rail 1041+↑v.val)) ⟨k,l⟩

theorem contact (h : LeftEq p (target y)) (g : Has p 0 2 2) :
    Ready (view (run p 482) (-160)) y (branch (read p)) := by
  obtain ⟨c,d,e⟩ := checked (p 2) (p 3) (p 4)
  exact Direct.transmit (t:=482) (w:=642) (z:=patch) (c:=edges)
    (width:=5) (input:=Eye.packet (p 2) (p 3) (p 4))
    (extent:=HiddenTile.Holly.Home.Sixteen.span (branch (read p)))
    (output:=HiddenTile.Holly.Home.Sixteen.code (branch (read p))) ⟨h,Eye.captures g⟩ d e

theorem selected (g : Ready x (issue y) 5) :
    Ready (run x period) y (branch (sample x)) := by
  have a := contact (arrival g) (header g)
  have e : view (run (port x) 482) (-160)=run x period := by
    funext j
    rw [port,Fir.view_run,view,view,←run_add]
    congr 1;omega
  rwa [e] at a

theorem bypass {j : Nibble} (g : Ready x (issue y) i)
    (d : plate.Works (delay i) (HiddenTile.Holly.Home.Sixteen.span j)
      (HiddenTile.Holly.Home.Sixteen.code j)) :
    Ready (run x period) y j := by
  have b := received (r:=plate) (n:=1041) (y:=y) g (by decide) aligned calm d
  have e : view (run x (2162+10*1041+plate.ticks))
      (↑(1041:Nat)-881-↑plate.width+↑plate.ticks)=run x period := by
    funext k
    rw [view,show (↑(1041:Nat)-881-↑plate.width+↑plate.ticks:Int)=0 by rfl,Int.zero_add]
    rfl
  rw [e] at b
  exact ⟨b.1,b.2⟩

def accepts (i : Nibble) := i=5 ∨ i=6 ∨ i=9 ∨ i=4 ∨ i=12
def result (i : Nibble) (b : Bool) : Nibble :=
  if i=5 then branch b else if i=6 then 5 else if i=9 then 11 else if i=4 then 13 else 12

theorem returned (g : Ready x (issue y) i) (h : accepts i) :
    Ready (run x period) y (result i (sample x)) := by
  rcases h with rfl|rfl|rfl|rfl|rfl
  · rw [result,if_pos rfl]
    exact selected g
  · exact bypass (j:=5) g bypass6
  · exact bypass (j:=11) g bypass9
  · exact bypass (j:=13) g bypass4
  exact bypass (j:=12) g bypass12

end Rule30.TrackChime.Gate
