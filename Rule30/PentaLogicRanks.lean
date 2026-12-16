import Rule30.PentaLogicWall
import Rule30.PentaNeedleRun

/-! Each of six moving binary ranks has the required complementation
period for all time, independently of the two wires and the mode. -/
namespace Rule30.Penta.Logic
open Watched.Control.Motion.Vault (Ray.walk)
open Ruler (frame)
set_option Elab.async false

def ray : Nat → Nat
  | 0 => 9
  | 1 => 8
  | 2 => 6
  | 3 => 5
  | 4 => 3
  | _ => 0

def key (p a b : Bool) : Needle.Key
  | 0 => a
  | 1 => b
  | 2 => true
  | 3 => true
  | 4 => !p
  | _ => output p a b

def scene (p a b : Bool) : Needle.View := fun t i =>
  frame (frame (row p a b) 32) (2*t) (220116+↑(ray i))

theorem sample (p a b : Bool) (t i : Nat) : scene p a b t i=
    run (row p a b) (32+2*t) (220116+↑(ray i)+↑(32+2*t)) := by
  rw [scene,←Ruler.add]
  rfl

private def segment (p a b : Bool) (i : Nat) :=
  Ray.walk (data p a b) 32 >>> ray i

private theorem checked (p a b : Bool) (i : Fin 6) :
    (segment p a b i.val).testBit 0=key p a b i.val ∧
    Ray.walk (segment p a b i.val) (2*2^i.val)=segment p a b i.val ^^^ 1 :=
  (show ∀p a b : Bool,∀i : Fin 6,(segment p a b i.val).testBit 0=key p a b i.val ∧
    Ray.walk (segment p a b i.val) (2*2^i.val)=segment p a b i.val ^^^ 1 by
      decide +kernel) p a b i

theorem masks (p a b : Bool) (i : Fin 6) : scene p a b 0 i.val=key p a b i.val := by
  have e := ((loaded p a b).run 32).higher (ray i.val) 0
  rw [Int.natCast_zero,Int.add_zero] at e
  rw [scene,Nat.mul_zero,Ruler.origin]
  exact e.trans (checked p a b i).1

theorem polarity (p a b : Bool) (i : Fin 6) (t : Nat) :
    scene p a b (t+2^i.val) i.val=(!scene p a b t i.val) := by
  have e := (((loaded p a b).run 32).higher (ray i.val)).changed (checked p a b i).2
  rw [scene,scene,Nat.add_comm t,Nat.mul_add,Ruler.add]
  exact Bool.eq_not_of_ne (Ruler.front e (2*t)).1

theorem clock (p a b : Bool) : Needle.Counts (scene p a b) 6 := by
  intro i l t h
  let j : Fin 6 := ⟨i,l⟩
  have flip : ∀t,scene p a b (t+2^i) i=(!scene p a b t i) := polarity p a b j
  have e : scene p a b t i=scene p a b 0 i := by
    obtain ⟨k,rfl⟩ := h
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,show 2^(i+1)*k+2^(i+1)=2^(i+1)*k+2^i+2^i by
        rw [Nat.pow_succ];omega,flip,flip,Bool.not_not]
      exact ih
  rw [flip,e]
  exact ⟨rfl,rfl⟩

end Rule30.Penta.Logic
