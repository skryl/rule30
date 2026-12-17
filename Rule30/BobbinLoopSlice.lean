import Rule30.BobbinLoopLive
import Rule30.BobbinOrbitResult

/-!
The same five raw sites distinguish P, Z and X. On a P turn, the
nearby five-cell interval 2558 through 2562 spells the newest Y.
The final site is the control contact.
-/
namespace Rule30.ForwardLoom.Bobbin.Loop
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Ivy.Bud (Stored check)
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four
open HiddenTile.Holly.Home.Four.Station
open HiddenTile.Fir (view)
open Recurrent (frame frame_add)
open Rule30.Packet (Has evolve)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 1400000

def moment (x : Row) := run x 64014
def choose (x : Row) (b : Bool) := Hub.replace x 2562 b
def marker (x : Row) : Word := [x 2558,x 2559,x 2560,x 2561,x 2562]
def active (x : Row) : Word := [x 2557,x 2569,x 2568,x 2573,x 2566]
def pair (x : Row) := marker x++active x

variable {x y : Row} {i : Value}

theorem segment (g : Round x i false y) :
    Has (moment x) 2533 (15+Four.span (Ring.code (items i)))
      (evolve (Ring.packet (Ring.code (items i))) 2) := by
  have a := Ring.before (k:=15) (y:=Ring.finish false (back false y)) g.ring
  have h := a.after (m:=15+Four.span (Ring.code (items i))) 2 (by omega)
  intro j l
  have z := h j l
  rw [mount,HiddenTile.Fir.view_run,←run_add,view] at z
  rw [z,moment]
  congr 1 <;> omega

theorem shown (g : Round x 3 false y) :
    marker (moment x)=Y ∧ active (moment x)=P := by
  have h : Has (moment x) 2533 45 (evolve (Ring.packet 8) 2) := segment g
  have a (j : Nat) (l : j<45) : moment x (2533+↑j)=(evolve (Ring.packet 8) 2).testBit j :=
    (h _ l).symm
  change [moment x (2533+↑(25:Nat)),moment x (2533+↑(26:Nat)),
      moment x (2533+↑(27:Nat)),moment x (2533+↑(28:Nat)),moment x (2533+↑(29:Nat))]=Y ∧
    [moment x (2533+↑(24:Nat)),moment x (2533+↑(36:Nat)),moment x (2533+↑(35:Nat)),
      moment x (2533+↑(40:Nat)),moment x (2533+↑(33:Nat))]=P
  rw [a _ (by decide),a _ (by decide),a _ (by decide),a _ (by decide),a _ (by decide),
    a _ (by decide),a _ (by decide),a _ (by decide),a _ (by decide),a _ (by decide)]
  decide +kernel

theorem fields (g : Round x i false y) :
    (i=3 → active (moment x)=P) ∧ (i=1 → active (moment x)=Z) ∧
    (i=0 → active (moment x)=X) ∧ (i=4 → active (moment x)=[true,false,true,true,true]) := by
  have a (j : Nat) (l : j<44) : moment x (2533+↑j)=
      (evolve (Ring.packet (Ring.code (items i))) 2).testBit j := by
    have s : 29≤Four.span (Ring.code (items i)) :=
      (by decide +kernel : ∀ q : Nibble,29≤Four.span q) _
    exact ((segment g) _ (by omega)).symm
  have d : active (moment x)=
      [moment x (2533+↑(24:Nat)),moment x (2533+↑(36:Nat)),moment x (2533+↑(35:Nat)),
       moment x (2533+↑(40:Nat)),moment x (2533+↑(33:Nat))] := rfl
  rw [d,a _ (by decide),a _ (by decide),a _ (by decide),a _ (by decide),a _ (by decide)]
  refine ⟨?_,?_,?_,?_⟩ <;> intro h <;> subst i <;> decide +kernel

theorem displayed (g : Round x 3 false y) (b : Bool) :
    marker (choose (moment x) b)=tag b ∧ active (choose (moment x) b)=P := by
  have h := (shown g).1
  simp only [marker,Y,List.cons.injEq] at h
  have a := (shown g).2
  unfold active at a
  simp [marker,tag,active,choose,Hub.replace,h.1,h.2.1,h.2.2.1,h.2.2.2.1,a]

theorem quiet (g : Round x 3 false y) : choose (moment x) false=moment x := by
  have h := (shown g).1
  simp only [marker,Y,List.cons.injEq] at h
  funext j
  rw [choose,Hub.replace]
  split
  · subst j;exact h.2.2.2.2.1.symm
  rfl

end Rule30.ForwardLoom.Bobbin.Loop
