import Rule30.ForwardLoomBendWheelProgram
import Rule30.RoutingSync

/-! The Compass stock contains a 010 in the next 25 sites at
every phase. Rewind the terminal western half-line, losing at
most 26 sites per tick. The remaining initial tail is explicit. -/
namespace Rule30.ForwardLoom.Bend.Wheel.Stop
open Rotor.Front.Pair.Compass (bit stock)
open Routing.Sync (slide Mark undo)
open HiddenTile.Willow (Slot)
open HiddenTile.Twig (Feed)

def ground (s : Int) : Row := fun j => bit (s+j)
private def offset (n : Nat) := ((0x63802008864298e84802008864298e84a96c6b9f08ca74ad80110c85004432140110c8531d0952d8d73e1194c0100440088642980110c80088010040110c85:Nat) >>> (5*n))%32

set_option maxHeartbeats 4000000 in
private theorem table : ∀n : Fin 101,offset n.val≤22 ∧
    Mark (ground n.val) (offset n.val) := by unfold Mark; decide +kernel

private theorem marker (s a : Int) : ∃b,a≤b ∧ b≤a+22 ∧ Mark (ground s) b := by
  let i : Fin 101 := ⟨((s+a)%101).toNat,by omega⟩
  have e : (i.val:Int)=(s+a)%101 := by unfold i;dsimp;omega
  obtain ⟨l,r,t,z⟩ := table i
  refine ⟨a+↑(offset i.val),by omega,by omega,?_,?_,?_⟩
  · unfold ground
    rw [bit.same (j:=(i.val:Int)+(offset i.val:Int)) (by omega)]; exact r
  · unfold ground
    rw [bit.same (j:=(i.val:Int)+((offset i.val:Int)+1)) (by omega)]; exact t
  unfold ground
  rw [bit.same (j:=(i.val:Int)+((offset i.val:Int)+2)) (by omega)]; exact z

theorem ground.next (s : Int) : slide (ground (s-10)) 1=ground (s+1) := by
  funext j
  have h := stock.next 0 (s+j-105)
  rw [Routing.Sync.one,ground,ground,ground,ground,localRule]
  unfold stock at h
  rw [show 95+(s+j-105)+11*↑(0+1:Nat)=s+1+j by omega,
    show 95+(s+j-105)+11*↑(0:Nat)=s-10+j by omega,
    show 95+(s+j-105+1)+11*↑(0:Nat)=s-10+(j+1) by omega,
    show 95+(s+j-105+2)+11*↑(0:Nat)=s-10+(j+2) by omega] at h
  exact h.symm

variable {x : Row} {f : Feed} {n m : Nat} {i : Slot}

theorem back {q s : Int} (g : ∀j≤q,step x j=bit (s+j)) :
    ∀j≤q-26,x j=bit (s-10+j) := by
  obtain ⟨b,l,u,h⟩ := marker (s+1) (q-25)
  rw [←ground.next] at h
  intro j a
  have k (r : Int) (v : r<b+3) : slide x 1 r=slide (ground (s-10)) 1 r := by
    rw [ground.next,ground,slide,run,run,show r+↑(1:Nat)=r+1 by omega,
      g _ (by omega),show s+(r+1)=s+1+r by omega]
  have e : Routing.Sync.Strip (slide (ground (s-10)) 1)
      (slide x 1) (slide (ground (s-10)) 1) j (b+3) := ⟨k,fun a _ => k a⟩
  exact (undo e h (by omega)).same j (by omega)

theorem rewind (t : Nat) (s q : Int) (g : ∀j≤q,run x t j=bit (s+j)) :
    ∀j≤q-26*↑t,x j=bit (s-10*↑t+j) := by
  induction t generalizing s q with
  | zero => simpa [run] using g
  | succ t ih =>
    have h := back (x:=run x t) g
    intro j a
    rw [ih _ _ h _ (by omega),show s-10-10*↑t+j=s-10*↑(t+1:Nat)+j by omega]

def depth (t : Nat) := 101*(36*t/101+1)-10*t

theorem bounds (t : Nat) : 26*t≤depth t ∧ depth t≤26*t+101 := by unfold depth;omega

theorem Script.tail (g : Script x f n m i) (k : Nat) :
    x (-1-↑(depth (anchor m))-↑k)=bit (16-↑k) := by
  have e (j : Int) (l : j≤1) : run x (anchor m) j=bit (17+j) := by
    rw [anchor,run_add];exact g.endAt.base j l
  rw [rewind _ _ _ e _ (by have := bounds (anchor m);omega)]
  apply bit.same
  unfold depth;omega

end Rule30.ForwardLoom.Bend.Wheel.Stop
