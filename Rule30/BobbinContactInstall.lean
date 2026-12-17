import Rule30.BobbinContactCheck

/-! A fixed patch width and backgrounds for each delay, with only five varying cells at time zero. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Contact
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Crossing (alarm reports pin)
open Echo (front)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

variable {x y : Row} {a b c d : Bool} {w : Word} {i j k m n p s t : Nat}

def patch (n : Nat) (a b : Bool) : Row := fun i =>
  if i<Echo.front 21 then Crossing.load (delay n) true true i else Pin.pattern (Echo.front 21) (bits a b) i

def row (n : Nat) (a b : Bool) := Copper.place (patch n a b) (base n)
def real (n : Nat) (a b : Bool) := run (row n a b)
def lower (n : Nat) := Crossing.floor (delay n)

def encoding (n : Nat) : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start _ := Crossing.first (delay n)
  data x := List.ofFn fun i : Fin (Crossing.width (delay n)) =>
    row n (Seam.firstBit x) (Seam.secondBit x) (Crossing.first (delay n)+↑i.val)

theorem top (n : Nat) (a b : Bool) : Top (patch n a b) (Echo.front 21) (bits a b) := by
  intro i
  rw [patch,if_neg (by omega)]
  exact Pin.top _ _ _

theorem nominal (n : Nat) : patch n true true=Crossing.load (delay n) true true := by
  have h := (Echo.anchored (delay n)).run (19*16777216-312738048)
  have z : Crossing.due (delay n)+(19*16777216-312738048)=0+16777216*(19+n) := by
    change ready n+_=_
    rw [(timing n).1]
    omega
  rw [←Ruler.add,z,Echo.verified Echo.chart.1 anchor] at h
  funext i
  by_cases l : i<Echo.front 21
  · rw [patch,if_pos l]
  have e := h (i-Echo.front 21).toNat
  rw [Echo.repeated _ _ _ _ (by omega),Ruler.origin,show Echo.front 21+↑(i-Echo.front 21).toNat=i by omega] at e
  rw [patch,if_neg l,Pin.pattern,e]

theorem reference (n : Nat) : row n true true=Echo.start (delay n) := by
  rw [row,nominal]
  rfl

theorem header (n : Nat) (a b : Bool) : Top (patch n a b) 0 788609 := by
  have h := (top n a b).higher 39
  rwa [show Echo.front 21+↑(39:Nat)=0 by decide,(inputs _ _).2.2.2.2.2.2.1] at h

theorem west (n : Nat) (a b : Bool) : Lower (patch n a b) (lower n) 0 := by
  have f : lower n<Echo.front 21 := by
    unfold lower Crossing.floor Crossing.base Echo.front pin;omega
  intro i
  rw [patch,if_pos (by omega)]
  exact Crossing.west _ _ _ _

theorem clear (n : Nat) (a b : Bool) (i : Int) (l : 20≤i) : patch n a b i=false := by
  rw [show i=0+↑i.toNat by omega,header]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 788609<2^20)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem installed (n : Nat) (a b : Bool) : (encoding n).row [a,b]=row n a b := by
  funext i
  rw [Encoding.row]
  dsimp only [encoding,Seam.firstBit,Seam.secondBit]
  by_cases h : i<Crossing.first (delay n)
  · rw [if_pos h,wall_read]
    have z := west n a b (Crossing.first (delay n)-i-1).toNat
    rw [show lower n-↑(Crossing.first (delay n)-i-1).toNat=base n+i by
      unfold Crossing.first lower base at *;omega] at z
    exact z.symm
  rw [if_neg h]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,
      show Crossing.first (delay n)+↑(i-Crossing.first (delay n)).toNat=i by omega]
    rfl
  rename_i f
  simp only [List.length_ofFn,Crossing.width] at f
  have z : row n a b i=false := clear n a b (base n+i) (by unfold Crossing.first base at *;omega)
  rw [z]
  exact (show ∀ k, (Period.mk [false] (by decide)).read k=false by intro k;simp [Period.read]) _

end Rule30.ForwardLoom.Bobbin.Fifo.Contact
