import Rule30.TrackChimeOctetCode

/-! One fixed stationary gate with a live phase-five input. -/
namespace Rule30.TrackChime.Octet
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Rule30.Packet (Has)
open Fir (view)
open Routing.Op (LeftEq)
open Ruler (frame)

def period := 14562
def issue (y : Row) := route plate 1157 y
def port (x : Row) := view (run x 13732) 276
def read (p : Row) := Eye.logic (p 2) (p 3) (p 4)
def sample (x : Row) := read (port x)
def target (y : Row) := Direct.install 830 1106 patch edges y
variable {x y p : Row} {i : Nibble}

theorem same {j : Int} (l : j<0) (h : ∀k : Int,j+14562≤k → k<0 → x k=y k) :
    issue x j=issue y j := by
  apply route_same plate 1157 l
  intro u a q
  exact h _ (by change j+3043+9*↑(1157:Nat)+↑(1106:Nat)≤u at a;omega) q

theorem arrival (g : Ready x (issue y) i) :
    LeftEq (port x) (target y) := by
  have a := (routed (r:=plate) (n:=1157) (y:=y) g (by decide)).sent
  have q := (launch (y:=plate.arm plan west 1157 y) g).1
  have v := (Receiver.prepared a q (by decide) aligned).2
  have z (j : Int) : plan.port (start x) 1157 plate.width j=port x (j-1106) := by
    rw [Transit.Plan.port,view,frame,start,Fir.view_run,view,←run_add,port,view]
    change run x (662+13070) (-645+(-12149-1106+j+13070))=run x 13732 (276+(j-1106))
    congr 1;omega
  intro j h
  rw [target,Direct.install]
  split
  · have e := Receiver.install a q (by decide) (j+1106)
      (by change j+1106<↑(1106:Nat)-2;omega)
    rw [z,Int.add_sub_cancel,Receiver.panel,if_pos (by omega)] at e
    rw [e,Receiver.bottom,Restart.under,Restart.under]
    change Restart.rewind _ _ _ (fun k => y (-830+(830-↑k-1))) _ =
      Restart.rewind _ _ _ (fun k => y (276+(-276-↑k-1))) _
    simp only [show ∀k : Nat,(-830:Int)+(830-↑k-1)=276+(-276-↑k-1) by intro;omega]
    rw [show plate.ticks=830 by rfl,show plate.clock=(fun r => edges >>> (2*r)) by rfl,
      show (↑(830:Nat)-↑(830:Nat)-(j+1106)-1:Int)=↑(830:Nat)-↑(1106:Nat)-↑(830:Nat)-j-1 by omega]
  have e := v (j+1106).toNat (by change _<1106;omega)
  rw [Int.zero_add,z,show (↑(j+1106).toNat:Int)-1106=j by omega] at e
  exact e.symm

private theorem atRail (x : Row) (k : Nat) :
    frame (start x) (plan.date 1157) (plan.rail 1157+↑k)=port x (0+↑k) := by
  rw [frame,start,Fir.view_run,view,←run_add,port,view]
  change run x (662+13070) (-645+(-12149+↑k+13070))=run x 13732 (276+(0+↑k))
  congr 1;omega

theorem header (g : Ready x (issue y) 5) : Has (port x) 0 2 2 := by
  have a := (routed (r:=plate) (n:=1157) (y:=y) g (by decide)).sent
  have d : plan.offset 5=0 := rfl
  intro k l
  rw [←atRail]
  have e := a.last (j:=plan.rail 1157+↑k) (by omega) (by omega)
  rw [d,Nat.mul_zero,Nat.add_zero] at e
  rw [e]
  exact (by decide +kernel : ∀v : Fin 2,(2:Nat).testBit v.val=
    if plan.rail 1157+↑v.val=plan.rail 1157+2*↑(0:Nat) then false else
      Rotor.Front.Pair.Compass.stock (plan.phase+plan.date 1157) (plan.rail 1157+↑v.val)) ⟨k,l⟩

theorem contact (h : LeftEq p (target y)) (g : Has p 0 2 2) :
    Ready (view (run p 830) (-276)) y (branch (read p)) := by
  obtain ⟨c,d,e⟩ := checked (p 2) (p 3) (p 4)
  exact Direct.transmit (t:=830) (w:=1106) (z:=patch) (c:=edges)
    (width:=5) (input:=Eye.packet (p 2) (p 3) (p 4))
    (extent:=HiddenTile.Holly.Home.Sixteen.span (branch (read p)))
    (output:=HiddenTile.Holly.Home.Sixteen.code (branch (read p))) ⟨h,Eye.captures g⟩ d e

theorem selected (g : Ready x (issue y) 5) :
    Ready (run x period) y (branch (sample x)) := by
  have a := contact (arrival g) (header g)
  have e : view (run (port x) 830) (-276)=run x period := by
    funext j
    rw [port,Fir.view_run,view,view,←run_add]
    congr 1;omega
  rwa [e] at a

theorem bypass {j : Nibble} (g : Ready x (issue y) i)
    (d : plate.Works (delay i) (HiddenTile.Holly.Home.Sixteen.span j)
      (HiddenTile.Holly.Home.Sixteen.code j)) :
    Ready (run x period) y j := by
  have b := received (r:=plate) (n:=1157) (y:=y) g (by decide) aligned calm d
  have e : view (run x (2162+10*1157+plate.ticks))
      (↑(1157:Nat)-881-↑plate.width+↑plate.ticks)=run x period := by
    funext k
    rw [view,show (↑(1157:Nat)-881-↑plate.width+↑plate.ticks:Int)=0 by rfl,Int.zero_add]
    rfl
  rw [e] at b
  exact ⟨b.1,b.2⟩


def accepts (i : Nibble) := i=5 ∨ i=6 ∨ i=9 ∨ i=4 ∨ i=12 ∨ i=10 ∨ i=13 ∨ i=2
def result (i : Nibble) (b : Bool) : Nibble :=
  if i=5 then branch b else if i=6 then 5 else if i=9 then 11 else
  if i=4 then 14 else if i=12 then 10 else if i=10 then 15 else if i=13 then 0 else 8

theorem returned (g : Ready x (issue y) i) (h : accepts i) :
    Ready (run x period) y (result i (sample x)) := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [result,if_pos rfl]
    exact selected g
  · exact bypass (j:=5) g bypass6
  · exact bypass (j:=11) g bypass9
  · exact bypass (j:=14) g bypass4
  · exact bypass (j:=10) g bypass12
  · exact bypass (j:=15) g bypass10
  · exact bypass (j:=0) g bypass13
  exact bypass (j:=8) g bypass2

def asked (x : Row) (m : Nat) := run x (1048576*m+13732) 276=false

theorem enabled {x y : Row} {i : Nibble} {m : Nat}
    (g : Ready (run x (1048576*m)) (issue y) i) : asked x m ↔ i=5 := by
  have a := (routed (r:=plate) (n:=1157) (y:=y) g (by decide)).first 0 (Nat.zero_le _)
  rw [asked,run_add]
  change point (run x (1048576*m)) 1157 0=false ↔ i=5
  rw [a,decide_eq_false_iff_not]
  exact (by decide +kernel : ∀j,¬0<Apex.delay j ↔ j=5) i

end Rule30.TrackChime.Octet
