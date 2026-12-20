import Rule30.LampStopEchoTrain

/-!
Any number of unchanged 632-ray plates can follow the empty
counter. Each moves the underflow certificate 224 sites to the
west, so one chosen site can detect every incoming count.
-/
namespace Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Stop
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Three (western)
open Ruler (frame)
open Twin.Stage
set_option maxHeartbeats 4600000
set_option maxRecDepth 8000
set_option Elab.async false

variable {x : Row} {w B i : Nat} {j : Int}

def align (x : Row) (w : Nat) := HiddenTile.Fir.view x (36-↑w)

theorem alignAt (a : At x w i) : At (align x w) 36 i := by
  refine ⟨by decide,?_,?_⟩
  · intro t l
    have h := a.stored t l
    rw [trit,Ruler.frame,Ruler.frame] at h
    rw [trit,Ruler.frame,Ruler.frame,align,HiddenTile.Fir.view_run,
      HiddenTile.Fir.view,HiddenTile.Fir.view,
      show (36:Int)-↑w+((2:Int)-↑(36:Nat)+↑t)=2-↑w+↑t by omega,
      show (36:Int)-↑w+((1:Int)-↑(36:Nat)+↑t)=1-↑w+↑t by omega]
    exact h
  funext j
  have h := congrFun a.tape j
  rw [drop,western,align,HiddenTile.Fir.view,
    show 36-↑w+ -↑(36+j:Nat)= -↑(w+j:Nat) by omega]
  exact h

theorem zero (a : At x w 0) :
    Ruler.frame (Rule30.run x 1440) 12 (-↑w-759)≠Rule30.run x 1440 (-↑w-759) := by
  have p := Post.raised (m:=0) (alignAt a)
  change Post.detector.fires (Rule30.run (align x w) 1440) at p
  intro g
  apply Post.forbidden _ p
  rw [align,HiddenTile.Fir.view_run,Ruler.frame,HiddenTile.Fir.view_run,
    HiddenTile.Fir.view,HiddenTile.Fir.view,
    show 36-↑w+(-795+↑(12:Nat))= -↑w-759+↑(12:Nat) by omega,
    show 36-↑w+ -795= -↑w-759 by omega]
  exact g

theorem copies (a : At x w 0) (k : Nat) : At (frame x (408*k)) (w+632*k) 0 := by
  induction k with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero,Ruler.origin] using a
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc,Ruler.add]
    exact Post.keep ih

def showAt (B k : Nat) := 12*B+408*k+1440
def markAt (w B k : Nat) : Int := -↑w-759+12*↑B-224*↑k

theorem broken (a : Armed x w B) (k : Nat) :
    frame (Rule30.run x (showAt B k)) 12 (markAt w B k)≠
      Rule30.run x (showAt B k) (markAt w B k) := by
  have g := zero (copies (empty a) k)
  rw [←Ruler.add] at g
  have f (t : Nat) (i : Int) :
      Rule30.run (frame x (12*B+408*k)) t i=
        Rule30.run x (12*B+408*k+t) (i+↑(12*B+408*k:Nat)) := by
    have h := congrFun (Ruler.add x (12*B+408*k) t) (i-↑t)
    rw [Ruler.frame,Ruler.frame,Int.sub_add_cancel,
      show i-↑t+↑(12*B+408*k+t:Nat)=i+↑(12*B+408*k:Nat) by omega] at h
    exact h.symm
  rw [Ruler.frame,←Rule30.run_add,f,f] at g
  intro h
  apply g
  rw [Ruler.frame,←Rule30.run_add,showAt] at h
  rw [show -↑(w+632*k:Nat)-759+↑(12*B+408*k:Nat)=markAt w B k by unfold markAt;omega,
    show -↑(w+632*k:Nat)-759+↑(12:Nat)+↑(12*B+408*k:Nat)=markAt w B k+↑(12:Nat)
      by unfold markAt;omega]
  exact h

def moves (j : Int) (w B : Nat) := ((-↑w-759+12*↑B-j).toNat+223)/224

theorem reachesAt (a : Armed x w B) (j : Int) :
    let k := moves j w B
    ∃t,showAt B k≤t ∧ t≤showAt B k+(j-markAt w B k).toNat ∧ Fires (Rule30.run x t) j := by
  exact reaches (by unfold markAt moves;omega) (broken a _)

theorem rings (a : Armed x w B) (j : Int) : ∃t,Fires (Rule30.run x t) j := by
  obtain ⟨t,_,_,p⟩ := reachesAt a j
  exact ⟨t,p⟩

end Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Stop
