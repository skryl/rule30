import Rule30.PentaTwistPlate

/-! Literal observations for each assignment of the two inputs.
There are simultaneous spatial and fixed-site temporal readings.
The times are witnesses for the write, with no role in the alarm. -/
namespace Rule30.Penta.Slant.Twist
open HiddenTile
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Balance (launch)
open HiddenTile.Balance.Socket (panel)
set_option Elab.async false

def originals : List Nat := [74,80,75,83,71,72,73,76,78,77,81,85]
def updates : List Nat := [70,69,66,75,71,72,79,73,82,74,77]
def dates : List Nat := [20,29,39,40,46,65,66,72,73,74,76]

def packed (x y : Bool) : Word :=
  let z := output x y
  z ++ List.replicate (9-z.length) false ++ [decide (7<z.length),decide (8<z.length)]

theorem distinct : originals.Nodup ∧ updates.Nodup ∧ dates.Pairwise (· < ·) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem checks : ∀x y : Bool,
    originals.map (film x y 0).testBit=control x y ∧
    updates.map (film x y 29).testBit=packed x y ∧
    dates.map (fun t => (film x y t).testBit (98-t))=packed x y ∧
    (film x y 0).testBit 80=x ∧ (film x y 0).testBit 81=false ∧
    (film x y 0).testBit 82=y ∧ (film x y 1).testBit 80=(x ^^ y) := by decide +kernel

variable (x y : Bool) (k : Nat) (w : Word)

def board (x y : Bool) (k : Nat) (w : Word) := panel (carrier x y) k w

theorem sample (t i : Nat) (hi : i<116) :
    run (board x y k w) t (launch k w.length+↑t+↑i)=(film x y t).testBit i := by
  have g := strip x y t i hi
  rw [board,Balance.Socket.front _ _ _ _ _ (by omega),←g,Int.zero_add]

theorem screen (t : Nat) (s : List Nat) (d : ∀i∈s,i<116) :
    read (run (board x y k w) t) (launch k w.length+↑t) s=s.map (film x y t).testBit := by
  apply List.map_congr_left
  intro i h
  exact sample _ _ _ _ _ _ (d i h)

theorem inputs :
    read (board x y k w) (launch k w.length) originals=control x y := by
  have h := screen x y k w 0 originals (by simp [originals])
  rw [run,Int.natCast_zero,Int.add_zero,(checks x y).1] at h
  exact h

theorem spatial :
    read (run (board x y k w) 29) (launch k w.length+29) updates=packed x y := by
  exact (screen x y k w 29 updates (by simp [updates])).trans (checks x y).2.1

theorem stationary :
    dates.map (fun t => run (board x y k w) t (launch k w.length+98))=packed x y := by
  rw [←(checks x y).2.2.1]
  apply List.map_congr_left
  intro t ht
  have h : t≤98 := by simp [dates] at ht;omega
  rw [show launch k w.length+98=launch k w.length+↑t+↑(98-t) by omega]
  exact sample _ _ _ _ _ _ (by omega)

theorem gate :
    let j := launch k w.length
    let z := board x y k w
    z (j+80)=x ∧ z (j+81)=false ∧ z (j+82)=y ∧ run z 1 (j+81)=(x ^^ y) := by
  obtain ⟨a,b,c,d⟩ := (checks x y).2.2.2
  dsimp only
  have s (i : Nat) (hi : i<116) :
      board x y k w (launch k w.length+↑i)=(film x y 0).testBit i := by
    simpa only [run,Int.natCast_zero,Int.add_zero] using sample x y k w 0 i hi
  exact ⟨(s 80 (by decide)).trans a,(s 81 (by decide)).trans b,
    (s 82 (by decide)).trans c,by
      rw [show launch k w.length+81=launch k w.length+↑(1:Nat)+↑(80:Nat) by omega]
      exact (sample x y k w 1 80 (by decide)).trans d⟩

end Rule30.Penta.Slant.Twist
