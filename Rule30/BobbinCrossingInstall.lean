import Rule30.BobbinCrossingWest

/-! A finite input patch between one fixed periodic west wall and a blank east side. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Crossing
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Pin (rate top pattern header input live elapsed time returnDate)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1300000

variable {x y : Row} {w : Word} {a b : Bool} {i j k m n p r s t : Nat}

def row (n : Nat) (a b : Bool) := Copper.place (load n a b) (base n)
def first (n : Nat) := floor n+1-base n
def width (n : Nat) := (19-floor n).toNat
def point (n t : Nat) (i : Int) := i+↑t-base n
def site (n t : Nat) := point n t pin
def view (n : Nat) (z : Row) (t : Nat) : Row := fun i => z (point n t i)

def encoding (n : Nat) : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start _ := first n
  data x := List.ofFn fun i : Fin (width n) =>
    row n (Seam.firstBit x) (Seam.secondBit x) (first n+↑i.val)

theorem clear (n : Nat) (a b : Bool) (i : Int) (l : 20≤i) : load n a b i=false := by
  rw [show i=0+↑i.toNat by omega,ceiling]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 788609<2^20)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem installed (n : Nat) (a b : Bool) : (encoding n).row [a,b]=row n a b := by
  funext i
  rw [Encoding.row]
  dsimp only [encoding,Seam.firstBit,Seam.secondBit]
  by_cases h : i<first n
  · rw [if_pos h,wall_read]
    have z := west n a b (first n-i-1).toNat
    rw [show floor n-↑(first n-i-1).toNat=base n+i by unfold first at *;omega] at z
    exact z.symm
  rw [if_neg h]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,show first n+↑(i-first n).toNat=i by omega]
    rfl
  rename_i f
  simp only [List.length_ofFn,width] at f
  have z : row n a b i=false := clear _ _ _ (base n+i) (by unfold first at *;omega)
  rw [z]
  exact (show ∀ k, (Period.mk [false] (by decide)).read k=false by intro k;simp [Period.read]) _

theorem physical (n : Nat) (a b : Bool) (t : Nat) :
    view n (run (row n a b) t) t=frame (load n a b) t := by
  funext i
  rw [view,row,point,Copper.translate,show base n+(i+↑t-base n)=i+↑t by omega]
  rfl

theorem location (n t : Nat) : site n t=↑t-↑(due n) := by
  unfold site point base
  omega

theorem geometry (n : Nat) :
    width n=406+40*due n ∧ first n= -368-41*↑(due n) ∧ site n (due n)=0 := by
  unfold width first floor
  rw [location]
  unfold base pin
  omega

theorem blank (n : Nat) (a b : Bool) (i : Int) (h : 37-↑(due n)<i) : row n a b i=false :=
  clear n a b (base n+i) (by unfold base pin;omega)

end Rule30.ForwardLoom.Bobbin.Fifo.Crossing
