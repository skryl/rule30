import Rule30.BobbinPinGate

/-! A common finite patch width, fixed periodic western wall and blank eastern exterior. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pin
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open QueueVeto.Frontier.Dual (Loaded strip)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

variable {w : Word} {i j k m n t : Nat} {a b : Bool}

def row (a b : Bool) := Copper.place (load a b) base
def width := ((21:Int)-base-1).toNat

def encoding : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start _ := 1
  data x := List.ofFn fun i : Fin width =>
    row (Seam.firstBit x) (Seam.secondBit x) (1+↑i.val)

theorem before (a b : Bool) : Copper.Before (load a b) base trigger (4+count) :=
  Copper.clean (response a b).1.1 (by decide : trigger<count)

theorem west (a b : Bool) : Lower (load a b) base 0 := by
  obtain ⟨r,c,h,_⟩ := before a b
  apply c.phase
  unfold count at h
  omega

theorem clear (a b : Bool) (i : Int) (l : 21≤i) : load a b i=false := by
  rw [show i=0+↑i.toNat by omega,ceiling]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 788609<2^21)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem installed (a b : Bool) : encoding.row [a,b]=row a b := by
  funext i
  rw [Encoding.row]
  dsimp only [encoding,Seam.firstBit,Seam.secondBit]
  by_cases h : i≤0
  · rw [if_pos (by omega),wall_read]
    have z := west a b (1-i-1).toNat
    rw [show base-↑(1-i-1).toNat=base+i by omega] at z
    exact z.symm
  rw [if_neg (by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,show 1+↑(i-1).toNat=i by omega]
    rfl
  rename_i f
  simp only [List.length_ofFn,width] at f
  have z : row a b i=false := clear a b (base+i) (by omega)
  rw [z]
  exact (show ∀ n, (Period.mk [false] (by decide)).read n=false by intro n;simp [Period.read]) _

def point (t : Nat) (i : Int) := i+↑t-base
def view (z : Row) (t : Nat) : Row := fun i => z (point t i)

theorem physical (a b : Bool) (t : Nat) :
    view (run (row a b) t) t=frame (load a b) t := by
  funext i
  rw [view,row,point,Copper.translate,show base+(i+↑t-base)=i+↑t by omega]
  rfl

theorem operands (a b : Bool) :
    let z := run (row a b) openAt
    z (point openAt (pin+1))=(!a) ∧ z (point openAt (pin+2))=(!b) ∧
      run (row a b) gate (point gate pin)=(a && b) := by
  have u := (literal a b).2.2
  have v := (assembled a b).2
  rw [ready,←physical] at v
  rw [←physical] at u
  exact ⟨u.1,u.2,v⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Pin
