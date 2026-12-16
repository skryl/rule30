import Rule30.HiddenTileHollySixteenTenLand
import Rule30.HiddenTileHollySupply

/-! All ten stored words return to the same four contiguous tap
sites, with an arbitrary common continuation for later commands. -/
namespace Rule30.HiddenTile.Holly.Home.Sixteen.Ten
open Routing.Op (LeftEq)
open Recurrent (frame)
open Fir (view)

def turn (y : Row) := Launch (arm 1070 (receiver y))
def period : Nat := 13263
def Present (x y : Row) (i : State) := Ready x y (key i)
def taps (i : State) : Nat := [2,1,10,7,15,8,13,14,4,3][i.val]!

variable {x y : Row} {i : State} {j : Int}

theorem loaded (y : Row) (i : State) : Present (place y (key i)) y i := placed _ _

theorem unique (i k : State) : taps i=taps k ↔ i=k := by decide +revert +kernel

theorem Present.show (g : Present x y i) (r : Fin 4) :
    x (9+↑r.val)=(taps i).testBit r.val := by
  have h : ∀k : State,∀u : Fin 4,9+u.val<span (key k) ∧
      (code (key k)).testBit (9+u.val)=(taps k).testBit u.val := by decide +kernel
  rw [←(h i r).2,g.word _ (h i r).1]
  congr 1;omega

theorem Present.launched (g : Present x (turn y) i) :
    Launched (start x) 1070 i (receiver y) := by
  have h := launch (y:=arm 1070 (receiver y)) g
  exact ⟨by decide,h⟩

theorem elapsed (x : Row) : final (port (start x) 1070)=run x period := by
  have e (z : Row) : frame z 1=view (run z 13) (-6) := by
    funext k
    rw [frame,view]
    congr 1;omega
  funext k
  rw [final,orbit,e,port.actual,start,Fir.view_run,←run_add,Fir.view_run,←run_add,
      Fir.view_run,←run_add,view,view,view,view]
  exact congrArg (run x period) (by omega)

theorem Present.returned (g : Present x (turn y) i) :
    Present (run x period) y (arrive i) := by
  have e := g.launched.receive
  rw [←elapsed]
  exact landed ⟨e.1,e.2⟩

theorem blockSame (n : Nat) (l : j<0)
    (h : ∀k,j+23*↑n≤k → k<0 → x k=y k) :
    build n x j=build n y j := by
  induction n generalizing j with
  | zero =>
    rw [build,build]
    exact h _ (by omega) l
  | succ n ih =>
    rw [build,build]
    apply Sixteen.same _ l
    intro t p q
    exact ih q (by intro k b d;exact h _ (by omega) d)

theorem armSame (n : Nat)
    (h : ∀k,j+1901+9*↑n≤k → k<0 → x k=y k) :
    arm n x j=arm n y j := by
  rw [arm,arm]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro w p _
    rw [target,target,view,view,panel,panel]
    split
    · rw [bottom,bottom]
      apply Birch.sameUnder _ _ _ _ (by omega)
      intro t b c
      rw [view,view]
      apply h _ (by unfold rail at b;omega) (by omega)
    rfl
  rfl

theorem turnSame (l : j<0)
    (h : ∀k,j+13263≤k → k<0 → x k=y k) :
    turn x j=turn y j := by
  rw [turn,turn,Launch,Launch]
  apply Home.batchSame send outgoing l
  intro w p _
  change j+19*↑(1:Nat)≤w at p
  rw [cold,cold]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro t a b
    rw [view,view]
    apply armSame 1070
    intro u c d
    apply Home.batchSame land safe d
    intro v e g
    change u+19*↑(1:Nat)≤v at e
    apply blockSame 18 g
    intro k r s
    exact h _ (by omega) s
  rfl

end Rule30.HiddenTile.Holly.Home.Sixteen.Ten
