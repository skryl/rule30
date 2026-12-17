import Rule30.BobbinLoopAlarm

/-!
The six-cell register is read in place. The west five cells expose
Z and then Y. On the X turn the east five simultaneously expose X.
On the next turn they expose P. A tick later the west five expose Y
again, with the same high at 2560 and the alarm contact at 2562.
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

def early (x : Row) := run x 64013
def window (x : Row) : Word := [x 2558,x 2559,x 2560,x 2561,x 2562,x 2563]
def east (x : Row) : Word := [x 2559,x 2560,x 2561,x 2562,x 2563]

variable {x y : Row} {i : Value}

theorem launch (g : Round x i false y) :
    Has (early x) 2532 (17+Four.span (Ring.code (items i)))
      (evolve (Ring.packet (Ring.code (items i))) 1) := by
  have a := Ring.before (k:=15) (y:=Ring.finish false (back false y)) g.ring
  have h := a.after (m:=17+Four.span (Ring.code (items i))) 1 (by omega)
  intro j l
  have z := h j l
  rw [mount,HiddenTile.Fir.view_run,←run_add,view] at z
  rw [z,early]
  congr 1 <;> omega

theorem sequence (g : Round x i false y) :
    (i=1 → window (early x)=Z++[true]) ∧
    (i=0 → window (early x)=Y++[false]) ∧
    (i=3 → window (early x)=true::P) ∧
    (i=2 ∨ i=4 → window (early x)=[true,true,false,false,true,false]) := by
  have f (j : Nat) (l : j<46) : early x (2532+↑j)=
      (evolve (Ring.packet (Ring.code (items i))) 1).testBit j := by
    have s : 29≤Four.span (Ring.code (items i)) :=
      (by decide +kernel : ∀ q : Nibble,29≤Four.span q) _
    exact ((launch g) _ (by omega)).symm
  have d : window (early x)=
      [early x (2532+↑(26:Nat)),early x (2532+↑(27:Nat)),early x (2532+↑(28:Nat)),
       early x (2532+↑(29:Nat)),early x (2532+↑(30:Nat)),early x (2532+↑(31:Nat))] := rfl
  rw [d,f _ (by decide),f _ (by decide),f _ (by decide),f _ (by decide),
    f _ (by decide),f _ (by decide)]
  refine ⟨?_,?_,?_,?_⟩
  · intro h;subst i;decide +kernel
  · intro h;subst i;decide +kernel
  · intro h;subst i;decide +kernel
  rintro (h|h) <;> subst i <;> decide +kernel

theorem overlap (g : Round x 0 false y) : marker (early x)=Y ∧ east (early x)=X := by
  have h := (sequence g).2.1 rfl
  simp only [window,Y,List.cons.injEq,List.cons_append,List.nil_append] at h
  simp [marker,east,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,X,Y]

theorem returns (g : Round x 3 false y) : east (early x)=P ∧ marker (run (early x) 1)=Y := by
  have h := (sequence g).2.2.1 rfl
  simp only [window,List.cons.injEq] at h
  exact ⟨h.2,by rw [early,←run_add];exact (shown g).1⟩

theorem leads (g : Round x 1 false y) : marker (early x)=Z := by
  have h := (sequence g).1 rfl
  simp only [window,Z,List.cons.injEq,List.cons_append,List.nil_append] at h
  simp [marker,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,Z]

end Rule30.ForwardLoom.Bobbin.Loop
