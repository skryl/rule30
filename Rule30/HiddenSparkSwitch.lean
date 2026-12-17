import Rule30.HiddenSparkGate
import Rule30.HiddenSparkDigits

/-!
At every later opportunity a single cell is sufficient to switch
from a sleeping tape to the active computation. This diagnostic
comparison is separate from the ordinary runs on the four inputs.
-/
namespace Rule30.HiddenSpark
open HiddenTile HiddenTile.Relay
open Ruler (frame)

def Rises (x : Row) := ∀ i : Nat, ∃ j : Int, Digit x (period i) j

theorem motion (m : Nat) (x : Row) (t : Nat) (j : Int) :
    frame (move m x) t j=frame x t (j-10*↑m) := by
  rw [frame,moved,frame,show j+↑t-10*↑m=j-10*↑m+↑t by omega]

theorem translate {x : Row} {j : Int} {p : Nat} (h : Digit x p j) (m : Nat) :
    Digit (move m x) p (j+10*↑m) := by
  constructor
  constructor
  · rw [motion,move,Int.add_sub_cancel]
    exact h.edge.1
  intro i hi
  rw [motion,move]
  exact h.edge.2 _ (by omega)

theorem delayed {x : Row} {j : Int} {p : Nat} (h : Digit x p j) (t : Nat) :
    Digit (frame x t) p j := by
  constructor
  rw [←Ruler.add]
  exact h.shift t

theorem rises (m : Nat) (w : Data) :
    Rises (input m w true true) := by
  intro n
  exact ⟨_,translate (protectedBit w n) m⟩

theorem still {a b : Bool} (m : Nat) (w : Data) (h : (a && b)=false) :
    frame (input m w a b) 17=input m w a b := by
  funext j
  rw [input,motion,reset w h]
  rfl

theorem fires (m : Nat) (w : Data) (a b : Bool) :
    (∃ t, hit (run (input m w a b) t)) ↔ Rises (input m w a b) := by
  rw [detects]
  constructor
  · intro e
    obtain ⟨rfl,rfl⟩ := Bool.and_eq_true_iff.mp e
    exact rises _ _
  intro h
  obtain ⟨j,u⟩ := h 0
  cases e : a && b
  · have g := u.edge.1
    have rr : frame (input m w a b) (period 0) = input m w a b := by
      funext i
      rw [input,motion,show period 0=17*4 by decide,sleep w e]
      rfl
    rw [rr] at g
    exact False.elim (g rfl)
  rfl

def trigger (m n : Nat) (w : Data) :=
  put (run (input m w false true) (170*n+2)) (pulseSite (m+17*n)) false

theorem armed (m n : Nat) (w : Data) :
    run (input m w false true) (170*n+2)=run (input (m+17*n) w false true) 2 := by
  have g : run (input m w false true) (170*n)=input (m+17*n) w false true := by
    funext i
    rw [input,input,moved]
    have z := congrFun (sleep w (a:=false) (b:=true) rfl (10*n)) (i-10*↑(m+17*n:Nat))
    rw [frame,show 17*(10*n)=170*n by omega,
      show i-10*↑(m+17*n:Nat)+↑(170*n:Nat)=i-10*↑m by omega] at z
    exact z
  rw [run_add,g]

theorem activate (m n : Nat) (w : Data) :
    run (input m w false true) (170*n+2) (pulseSite (m+17*n))=true ∧
      trigger m n w=run (input (m+17*n) w true true) 2 := by
  rw [trigger,armed]
  exact control _ _ _ _

theorem triggered (m n : Nat) (w : Data) :
    hit (run (trigger m n w) (915+68*(m+17*n))) ∧
      ∀ t<915+68*(m+17*n), ¬hit (run (trigger m n w) t) := by
  rw [(activate m n w).2,←run_add,
    show 2+(915+68*(m+17*n))=917+68*(m+17*n) by omega]
  obtain ⟨a,b⟩ := first (m+17*n) w
  exact ⟨a,fun t l => by rw [←run_add];exact b _ (by omega)⟩

end Rule30.HiddenSpark
