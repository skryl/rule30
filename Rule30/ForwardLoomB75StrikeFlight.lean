import Rule30.ForwardLoomB75StrikePin

namespace Rule30.ForwardLoom.B75.Strike
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly
open Rule30.HiddenTile.Holly.Home.Nine
open Rule30.Recurrent (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
set_option Elab.async false

open Meter (spins spinCost spinApply rotated)
open Home (loadSame batchSame)

def length (k : Nat) := 12287+73*k
def depth (k : Nat) := 1031+6*k
def control (k : Nat) (post : Code) (y : Row) :=
  issue false (depth k) (load post y)
def dock (x : Row) (d p : Nat) := view (run x d) (-6*↑p)
def Takes (x y : Row) (i : Phase) (k d p : Nat) (post : Code) :=
  Flight false (dock x d p) (depth k) i (load post y)

theorem docked (x : Row) (p : Nat) : frame x p=dock x (13*p) p := by
  funext j
  rw [frame,dock,view]
  congr 1;omega

variable {x y : Row} {i : Phase} {k d p : Nat} {post : Code} {j : Int}

theorem Takes.read (g : Takes x y i k d p post) (l : cost post+p=5+k) :
    Held (run x (length k+d-13*p)) y (apply post (arrive i)) := by
  have b := Held.step (a:=post) (y:=y) (Flight.read g)
  have e : frame (view (run (dock x d p) (1847+10*depth k+13*(landing false).length))
      (↑(depth k)-971-6*↑(landing false).length)) (cost post)=run x (length k+d-13*p) := by
    funext j
    rw [dock,frame,Fir.view_run,←run_add,Fir.view_run,←run_add,view,view]
    have a : (landing false).length=5 := rfl
    unfold depth length
    congr 1 <;> omega
  rw [e] at b
  exact b

theorem controlSame (l : j<0) (s : cost post+p=5+k)
    (h : ∀t : Int,j+↑(length k)-19*↑p≤t → t<0 → x t=y t) :
    control k post x j=control k post y j := by
  rw [control,control,issue,issue,Launch,Launch]
  apply batchSame send outgoing l
  intro w v _
  change j+19*↑(19:Nat)≤w at v
  rw [Home.cold,Home.cold]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro t a _
    rw [view,view]
    apply Home.Nine.armSame
    intro u c f
    apply batchSame (landing false) (landing.safe _) f
    intro r e g
    apply loadSame post g
    intro z b m
    have o : (landing false).length=5 := rfl
    unfold depth at c
    exact h _ (by unfold length;omega) m
  rfl

def first (y : Row) := supply (control 36 (spins 34) y)
def begins (x y : Row) (m : Slot) := Contact x (control 36 (spins 34) y) m
def startPhase (m : Slot) (b : Bool) := rotated 34 (arrive (image m b))

variable {m : Slot}

theorem begins.flight (g : begins x y m) (b : Bool) :
    Takes (pin x b) y (image m b) 36 72 7 (spins 34) :=
  ⟨by decide,g.launch b⟩

theorem begins.result (g : begins x y m) (b : Bool) :
    Held (run (pin x b) 14896) y (startPhase m b) := by
  have a := (g.flight b).read (by rw [spinCost])
  rw [spinApply] at a
  exact a

theorem firstSame (l : j<0)
    (h : ∀r : Int,j+14915≤r → r<0 → x r=y r) :
    first x j=first y j := by
  apply batchSame initial guards.1 l
  intro v e b
  apply batchSame [316331] (by simp [guards.2.1]) b
  intro w a c
  apply batchSame second guards.2.2 c
  intro s z f
  apply controlSame (p:=7) f (by rw [spinCost])
  intro u g d
  change j+19*↑(1:Nat)≤v at e
  change v+19*↑(1:Nat)≤w at a
  change w+19*↑(5:Nat)≤s at z
  exact h _ (by unfold length at g;omega) d

end Rule30.ForwardLoom.B75.Strike
