import Rule30.ForwardLoomB75HarborProof

namespace Rule30.ForwardLoom.B75.Harbor
open Rule30.TagRelay Rule30.TagRelay.Apex
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home.Sixteen (Nibble Ready span code)
open Rule30.Ruler (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
open Rule30.Packet (Has agree evolve)
open Rule30.Plan.Packed (join)
open Rule30.TrackChime hiding span
open Rule30.TrackChime.Trio (State)
open Rule30.HiddenTile.Ivy.Bud (Stored)
set_option Elab.async false
set_option maxHeartbeats 2000000

/-! Terminal interface to the three live states of the Diagonal gate.
No change to the orbit or selection of a probe by the observer. -/

def terminal (a : Lane) (y : Row) := link a (lens a y)
def window (x : Row) (a : Lane) := view (run x (flight a)) (site a)
def port (x : Row) := view x 242

variable {x y : Row} {b : Bool} {a : Lane}

theorem connect (g : Ready (port x) (link a y) (Courier.label b)) :
    Stored (window x a) y 7 (raw b) := by
  obtain ⟨h,q,v⟩ := links a b
  have u := Direct.transmit (x:=port x) (y:=y) (w:=spanIn a) (z:=patch a)
    (c:=edges a) (t:=flight a) (width:=span (Courier.label b)) (input:=code (Courier.label b))
    (output:=raw b) (extent:=7) g h v
  have e : view (run (port x) (flight a)) (↑(flight a)-↑(spanIn a))=window x a := by
    funext j
    rw [port,Fir.view_run,window,view,view,view,←Int.add_assoc,(timing a).2.1]
  rwa [e] at u

theorem receive (g : Stored (window x a) (lens a y) 7 (raw b)) :
    Ready (run x 655) y (label a b) := by
  obtain ⟨h,q,v⟩ := lenses a b
  have u := Direct.transmit (x:=window x a) (y:=y) (w:=spanOut a) (z:=face a)
    (c:=clock a) (t:=listen a) (width:=7) (input:=raw b)
    (extent:=span (label a b)) (output:=code (label a b)) g h v
  have e : view (run (window x a) (listen a)) (↑(listen a)-↑(spanOut a))=run x 655 := by
    funext j
    rw [window,Fir.view_run,←run_add,(timing a).1,view,view,(timing a).2.2,
      ←Int.add_assoc,Int.add_right_neg,Int.zero_add]
  rwa [e] at u

theorem landed (g : Ready (port x) (terminal a y) (Courier.label b)) :
    Ready (run x 655) y (label a b) := receive (connect g)

theorem active (a : Lane) (b : Bool) : 26≤span (label a b) ∧
    (evolve (code (label a b)) 7).testBit 10=b ∧
    (evolve (code (label a b)) 8).testBit 9=true := by decide +revert +kernel

theorem line (g : Ready (port x) (terminal a y) (Courier.label b)) :
    run x 662 17=b ∧ run x 663 17=true := by
  obtain ⟨l,h,u⟩ := active a b
  have f := (landed g).word.after (m:=11) 7 (by exact Nat.le_trans (by decide) l)
  have k := (landed g).word.after (m:=10) 8 (by exact Nat.le_trans (by decide) l)
  rw [←run_add] at f k
  exact ⟨(f 10 (by decide)).symm.trans h,(k 9 (by decide)).symm.trans u⟩

def program (p : Diagonal.Policy) (d : Nat) (y : Row) :=
  (Bridge.compile (Diagonal.table p (Diagonal.mode d 0))).tape (Sequence.lay Diagonal.pad y)

theorem update {p : Diagonal.Policy} {d : Nat}
    (g : Ready (port x) (terminal a (program p d y)) (Courier.label b)) :
    Ready (run x 1035661) y (Diagonal.encode (p.next (Diagonal.mode d 0) (state a) b)) := by
  have v := landed g
  unfold label program at v
  have f := Sequence.send (Bridge.update _ v)
  rw [←run_add,←run_add,Diagonal.update,Diagonal.cost] at f
  exact f

end Rule30.ForwardLoom.B75.Harbor
