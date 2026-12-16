import Rule30.PentaEqualPanel

namespace Rule30.Penta.Equal
open Rotor.Front.Pair.Compass
open Queue.Fast (Top)
open Watched.Control.Motion.Vault (Ray.walk)
open HiddenTile.Ivy.Fifo (Word line)
open Bridge (q stepSize)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
variable {x y : Bool}

def key (x y : Bool) : Veil.Key := Veil.mask q 2 (phase x y)
def value (x y : Bool) : Nat → Bool
  | 0 => x
  | 1 => y
  | 2 => !x && y
  | _ => x

theorem measured (x y : Bool) (i : Fin 4) : key x y i.val=
    (Ray.walk (bits x y) (8*Veil.off 2 i.val)).testBit (36-dist i.val) := by
  let j := 36-dist i.val
  have f : -36+(j:Int)= -↑(dist i.val) := by
    have v : dist i.val≤36 := (show ∀z : Fin 4,dist z.val≤36 by decide) i
    unfold j;omega
  have e := (cropped x y).run (q.P*Veil.off 2 i.val) j
  rw [f,raw,q.offset,stepSize] at e
  rw [key,Veil.mask,taps i,e]

theorem masks (x y : Bool) (i : Fin 3) : key x y i.val=value x y i.val := by
  rw [measured x y ⟨i.val,by omega⟩]
  have f : ∀z : Fin 3,
      (Ray.walk (bits x y) (8*Veil.off 2 z.val)).testBit (36-dist z.val)=
        value x y z.val := by cases x <;> cases y <;> decide +kernel
  exact f i

set_option maxRecDepth 48000 in
theorem last : key true true 3=true := by
  have g : key true true 3=(Ray.walk (bits true true) (8*Veil.off 2 3)).testBit
      (36-dist 3) := measured true true 3
  have z : Queue.Fast.Film.Checks (bits true true) 38 14 (8*Veil.off 2 3) 191062992239 := by
    decide +kernel
  rw [g,Queue.Fast.Film.verify z]
  decide +kernel

set_option maxHeartbeats 200000
theorem canonical (x y : Bool) : Veil.install q [x,y]=phase x y := by
  have h : Veil.mask q 2 0 0=true := masks true true 0
  have m : Veil.mask q 2 0 1=true := masks true true 1
  have n : Veil.mask q 2 2 1=false := masks false false 1
  have r : Veil.fit q [x,y] 1=if x then 0 else 2 := by
    rw [Veil.fit,Veil.fit,show [x,y].length=2 from rfl,h,
        show [x,y].getD 0 false=x from rfl]
    cases x <;> rfl
  rw [Veil.install,show [x,y].length=2 from rfl,Veil.fit,r,
      show [x,y].length=2 from rfl,show [x,y].getD 1 false=y from rfl]
  cases x
  · rw [show (if false=true then 0 else 2 : Nat)=2 from rfl,n]
    cases y <;> rfl
  rw [show (if true=true then 0 else 2 : Nat)=0 from rfl,m]
  cases y <;> rfl

theorem loaded (x y : Bool) : Veil.Loaded q [x,y] (phase x y) := by
  rw [←canonical]
  exact Veil.loads _ _

theorem source (x y : Bool) : raw x y=Veil.board q [x,y] := by
  rw [raw,Veil.board,canonical]

end Rule30.Penta.Equal
