import Rule30.DoubleTapePentRadixSlot
import Rule30.DoubleTapePentRewriteStream

/-!
The first operand is a returned digit. It may spend any prescribed
number of ticks on a blank interval before it becomes the west input.
The receiver folds it back to the same stationary interface.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Intake
open Two.Feedback Routing.Op
open Quad (time cells)
set_option Elab.async false

def margin (k : Nat) := 175+k
def period (k : Nat) := 3048+11*k
def date (k : Nat) := k+9
def remaining (k : Nat) := 3039+10*k
def site (k : Nat) : Int := -8-(k:Int)
def window (k : Nat) (x : Row) : Row := fun i => x (i-(7+(k:Int)))
def supply (k : Nat) (y : Row) :=
  (Rewrite.spacer k).load (make (Pent.supply (margin k) y))
def edit (k : Nat) (x : Row) := Recurrent.toggle (run x (date k)) (site k)

def Ready (k : Nat) (x y : Row) (b : Bool) :=
  Down x (supply k y) ∧ Rewrite.Signal x b
def Live (k : Nat) (z y : Row) (b : Bool) :=
  Slot (window k z) (Pent.supply (margin k) y) b

variable {k n : Nat} {b : Bool} {x y z : Row}

theorem total (k : Nat) : date k+remaining k=period k := by
  unfold date remaining period;omega

theorem supply.pins (k : Nat) (h : Pins x n y) :
    Pins (supply k x) (period k+n) (supply k y) := by
  rw [show period k+n=(Rewrite.spacer k).width+(52+(613+cells (margin k)+n)) by
    simp only [period,Rewrite.spacer,cells,margin];omega]
  exact Routing.Op.preserve (Rewrite.safe_gap _) (make.pins (Pent.supply.pins (margin k) h))

theorem signal (h : Mode x (phase b)) : Rewrite.Signal x b := by
  have a := Rewrite.signal h
  rwa [show Rewrite.active (phase b)=b by cases b <;> rfl] at a

theorem aligned (k : Nat) (x : Row) :
    dock (Rewrite.wait x k)=window k (run x (date k)) := by
  funext j
  rw [dock,shift,Routing.Op.turn,window,date,run_add]
  change run (fun i => run x k (i+ -2-↑k)) 9 (j+1+9-15)=_
  rw [show (fun i : Int => run x k (i+ -2-↑k))=(fun i => run x k (i-(2+↑k))) by
    funext i;congr 1;omega,Recurrent.translate]
  congr 1;omega

theorem Ready.live (h : Ready k x y b) : Live k (run x (date k)) y b := by
  have a := formed (Rewrite.far (k:=k) (y:=make (Pent.supply (margin k) y)) h.1)
    (Rewrite.reach (k:=k) (y:=make (Pent.supply (margin k) y)) h.1 h.2)
  rwa [aligned] at a

theorem Live.raw (s : Live k z y b) :
    z (site k)=(!b) ∧ z (site k+1)=false ∧ z (site k+2)=true ∧ z (site k+3)=true := by
  unfold Live at s
  unfold site
  refine ⟨?_,?_,?_,?_⟩
  · rw [show -8-(k:Int)= -1-(7+k) by omega];exact s.operand
  · rw [show -8-(k:Int)+1=0-(7+k) by omega];exact s.separator
  · rw [show -8-(k:Int)+2=1-(7+k) by omega];exact s.east
  rw [show -8-(k:Int)+3=2-(7+k) by omega];exact s.guard

theorem Live.read (s : Live k z y b) : run z 1 (site k+1)=b := by
  have h := Slot.read s
  unfold window at h
  rw [Recurrent.translate,show 0-(7+(k:Int))=site k+1 by unfold site;omega] at h
  exact h

theorem Live.send (s : Live k z y b) :
    Down (run z (remaining k)) y ∧ Mode (run z (remaining k)) (phase b) := by
  have h := Pent.send (q:=phase b) (d:=margin k) (y:=y) (Slot.answer s)
  dsimp only at h
  rw [Three.Cards.recurrent_after,Five.Guarded.after_after,
    show 13*2+(455+time (margin k))=remaining k by unfold time margin remaining;omega] at h
  have e : Five.Guarded.after (window k z) (remaining k)
      (19*2+(611+cells (margin k)))=run z (remaining k) := by
    funext i
    unfold window
    rw [Five.Guarded.after,shift,Ruler.frame,Recurrent.translate]
    congr 1
    unfold remaining cells margin
    omega
  rwa [e] at h

theorem Ready.send (h : Ready k x y b) :
    Down (run x (period k)) y ∧ Mode (run x (period k)) (phase b) := by
  rw [←total,run_add];exact h.live.send

theorem one (k : Nat) (x : Row) (i : Int) :
    edit k x i≠run x (date k) i ↔ i=site k := Recurrent.toggle_one _ _ _

theorem Ready.switched (h : Ready k x y b) : Live k (edit k x) y (!b) := by
  have e : window k (edit k x)=Recurrent.toggle (window k (run x (date k))) (-1) := by
    funext j
    simp only [edit,window,Recurrent.toggle,site]
    split
    · rw [if_pos (by omega)]
    rw [if_neg (by omega)]
  unfold Live
  rw [e]
  exact Slot.edit h.live

theorem Ready.causal (h : Ready k x y b) :
    run x (date k+1) (site k+1)=b ∧ run (edit k x) 1 (site k+1)=(!b) ∧
    Mode (run x (period k)) (phase b) ∧
    Mode (run (edit k x) (remaining k)) (phase (!b)) := by
  rw [run_add]
  exact ⟨h.live.read,h.switched.read,h.send.2,h.switched.send.2⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Intake
