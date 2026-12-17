import Rule30.TagRelayApexCross

/-!
The normal message from phase 3 begins with 11. All four assignments to
these two adjacent sites have valid landings, even with the whole
eastern continuation left unspecified. No command is changed.
-/
namespace Rule30.TrackCanvas.Landing
open TagRelay.Apex
open HiddenTile HiddenTile.Holly
open HiddenTile.Holly.Home.Four (Nibble Store shell span)
open HiddenTile.Ivy.Bud (Stored check)
open Rule30.Packet (Has evolve)
open Plan.Packed (join)
open Fir (view)
open Routing.Op (LeftEq)
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
set_option Elab.async false

def target (a b : Bool) : Nibble := [0,2,1,3][a.toNat+2*b.toNat]!
def word (a b : Bool) := Cross.message 3-3+a.toNat+2*b.toNat
def first (a b : Bool) := evolve (join 1 2 2 (word a b)) 1

private def guide (a b : Bool) : Two.Feedback.Control.Dense.Steps := [
  [(36,"33331"),(39,"33313"),(42,"33313"),(42,"33331"),(43,"33313"),(43,"33133"),(44,"33331"),
   (43,"33313"),(45,"33331"),(43,"33313"),(43,"33313"),(40,"33331"),(37,"33331")],
  [(36,"33331"),(39,"33313"),(40,"31333"),(40,"33331"),(38,"33331"),(41,"13333"),(42,"33133"),
   (42,"33133"),(44,"33331"),(42,"33331"),(44,"33313"),(45,"33313"),(45,"1313113")],
  [(36,"33331"),(38,"33313"),(38,"33313"),(38,"33331"),(39,"33331"),(38,"33331"),(40,"33133"),
   (38,"33331"),(41,"13333"),(42,"33133"),(42,"33133"),(44,"33331"),(42,"33331")],
  [(36,"33331"),(38,"33313"),(39,"33331"),(40,"33133"),(40,"33331"),(41,"33331"),(41,"33331"),
   (39,"33331"),(41,"31333"),(42,"31333"),(41,"33331"),(40,"33331"),(39,"33313")]
  ][a.toNat+2*b.toNat]!

private theorem checked (a b : Bool) :
    check (span (Cross.arrive (target a b))) (shell (Cross.arrive (target a b)))
      Cross.land (guide a b) 38 (first a b)=true := by decide +revert +kernel

variable {x y z : Row} {a b : Bool}

theorem payload (h : Has x 0 38 (Cross.message 3))
    (e : ∀j : Int,j≠0 → j≠1 → z j=x j) (u : z 0=a) (v : z 1=b) :
    Has z 0 38 (word a b) := by
  intro j l
  by_cases c : j=0
  · subst j
    rw [show (0:Int)+↑(0:Nat)=0 by rfl,u]
    cases a <;> cases b <;> rfl
  by_cases d : j=1
  · subst j
    rw [show (0:Int)+↑(1:Nat)=1 by rfl,v]
    cases a <;> cases b <;> rfl
  have q : ∀a b : Bool,∀k : Fin 38,2≤k.val →
      (word a b).testBit k.val=(Cross.message 3).testBit k.val := by decide +kernel
  rw [e _ (by omega) (by omega),←h _ l]
  exact q _ _ ⟨j,l⟩ (by dsimp;omega)

theorem landed (g : LeftEq x (Cross.supply y)) (h : Has x 0 38 (Cross.message 3))
    (e : ∀j : Int,j≠0 → j≠1 → z j=x j) (u : z 0=a) (v : z 1=b) :
    Store (view (run z 170) (-79)) y (Cross.arrive (target a b)) := by
  have w : Has z (-2) 2 2 := by
    intro r l
    rw [e _ (by omega) (by omega),g _ (by omega),Cross.supply,if_neg (by omega)]
    congr 1;omega
  have q := (w.append (payload h e u v)).after (m:=38) 1 (by decide)
  have c : Stored (view (run z 1) (-1)) (batch Cross.land y) 38 (first a b) := by
    constructor
    · intro j l
      rw [←(Cross.first_tick g h).base _ l,view,view]
      exact light_cone (fun r _ hi => e r (by omega) (by omega))
    intro r l
    rw [view,Int.zero_add]
    exact q r l
  have d := Holly.route Cross.land_safe c (checked a b)
  have k : Recurrent.frame (view (run z 1) (-1)) Cross.land.length=view (run z 170) (-79) := by
    funext j
    rw [Recurrent.frame,Fir.view_run,←run_add,view,view,show Cross.land.length=13 from rfl]
    congr 1 <;> omega
  rwa [k] at d

end Rule30.TrackCanvas.Landing
