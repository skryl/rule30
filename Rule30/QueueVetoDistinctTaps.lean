import Rule30.QueueVetoDistinctReceiver

/-! Clock laws for a 13-cell, five-input-site image. The timer
begins at tick 7 of the original row. -/
namespace Rule30.QueueVeto.Distinct
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Penta.Match.Tide (Lane)
open Both (program word initial tape answer rankBit touch)
open Pin.Passage (Verdict)
open Tidepool (Pool)
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
open Watched.Control.Motion.Vault (Ray.walk)

def data (a b : Bool) : Nat := if a then (if b then 4663 else 4915) else (if b then 7863 else 8115)
def offset : Nat → Nat
  | 0 => 11
  | 1 => 9
  | 2 => 8
  | 3 => 6
  | 4 => 5
  | 5 => 3
  | _ => 0

def viewOf (x : Row) (o : Int) : View := fun t i =>
  Ruler.frame x (7+t) (o+↑(offset i))

variable {x : Row} {o : Int} {a b : Bool} (s : Top x o (data a b))
include s

theorem bitsOf (i : Fin 7) : viewOf x o 0 i.val=rankBit a b i.val := by
  exact ((s.run 7) (offset i.val)).trans
    ((by decide +kernel : ∀a b,∀i : Fin 7,
      (Ray.walk (data a b) 7).testBit (offset i.val)=rankBit a b i.val) a b i)

theorem phaseOf (i : Fin 7) : Rightmost
    (Ruler.frame (Ruler.frame x 7) (2^i.val)) (Ruler.frame x 7) (o+↑(offset i.val)) :=
  ((s.run 7).higher (offset i.val)).changed
    ((by decide +kernel : ∀a b,∀i : Fin 7,
      let v := Ray.walk (data a b) 7 >>> offset i.val
      Ray.walk v (2^i.val)=v ^^^ 1) a b i)

theorem toggleOf (t : Nat) (i : Fin 7) :
    viewOf x o (t+2^i.val) i.val=(!viewOf x o t i.val) := by
  have h := (Ruler.front (phaseOf s i) t).1
  rw [←Ruler.add,←Ruler.add,←Ruler.add,Nat.add_comm (2^i.val)] at h
  have k : viewOf x o (t+2^i.val) i.val≠viewOf x o t i.val := h
  cases e : viewOf x o (t+2^i.val) i.val <;> cases f : viewOf x o t i.val <;>
    simp_all

theorem repeatsOf (t d : Nat) (i : Fin 7) (l : 2^(i.val+1) ∣ d) :
    viewOf x o (t+d) i.val=viewOf x o t i.val := by
  obtain ⟨j,rfl⟩ := l
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,show 2^(i.val+1)=2^i.val+2^i.val by rw [Nat.pow_succ,Nat.mul_two],
      ←Nat.add_assoc,toggleOf s,toggleOf s,Bool.not_not]
    rwa [show 2^i.val+2^i.val=2^(i.val+1) by rw [Nat.pow_succ,Nat.mul_two]]

theorem rawCountsOf : Counts (viewOf x o) 7 := by
  intro i h t l
  let j : Fin 7 := ⟨i,h⟩
  have f := repeatsOf s 0 t j l
  rw [Nat.zero_add] at f
  exact ⟨f,(toggleOf s t j).trans (congrArg (!·) f)⟩

end Rule30.QueueVeto.Distinct
