import Rule30.WatchHeadCanalDockSeedResult

/-! At the first trial, site -7 is the actual upper record marker.
It rejects an empty tape on every nonempty input. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Seed.Space
open Compass.Pulse (Word)
open Fast (Top)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)

theorem top : Top initial (-87) 190678 := by
  have h := Seed.top.higher 6392
  rw [show seed>>>6392=190678 by decide +kernel] at h
  exact h

theorem repeat128 (k : Nat) : Ray.walk 190678 (128*k)=190678 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ,←add,ih];decide +kernel

def shape : Word → Nat
  | [] => 191361
  | false::_ => 191360
  | true::_ => 191248

theorem pattern (v : Word) : Ray.walk 190678 (2*launch 3 v)=shape v := by
  rw [formula]
  cases v with
  | nil => decide +kernel
  | cons a v =>
    rw [body]
    cases a
    · rw [show 2*(2^3*(4+2*false.toNat+8*body v+1))=128*body v+80 by simp;omega,
        ←add,repeat128]
      exact (by decide +kernel : Ray.walk 190678 80=191360)
    rw [show 2*(2^3*(4+2*true.toNat+8*body v+1))=128*body v+112 by simp;omega,
      ←add,repeat128]
    exact (by decide +kernel : Ray.walk 190678 112=191248)

theorem arrival (a : Bool) (v : Word) :
    Top (run (board (a::v)) (2*first a v)) (-7) (shape (tape a v)) := by
  have q := top.run (2*launch 3 (tape a v))
  rw [pattern] at q
  intro i
  rw [forward,join,slide,←q i,frame,aim]
  congr 1
  omega

theorem empty (a : Bool) (v : Word) :
    run (board (a::v)) (2*first a v) (-7)=true ↔ tape a v=[] := by
  have h := arrival a v 0
  rw [Int.natCast_zero,Int.add_zero] at h
  rw [h]
  cases tape a v with
  | nil => simp [shape]
  | cons b w => cases b <;> simp [shape] <;> decide

theorem pin (w : Word) : (sender w).tap 5=pivot w-7 := by
  have q : Rightmost (frame initial 64) initial (-87) := top.changed (by decide +kernel)
  have z := Ruler.front q (age w)
  rw [←Ruler.add,Nat.add_comm 64,Ruler.add] at z
  have e (i : Int) : board w i=frame initial (age w) (i+displacement w-↑(age w)) := by
    rw [board,slide,frame,Int.sub_add_cancel]
  have f (i : Int) : frame (board w) 64 i=
      frame (frame initial (age w)) 64 (i+displacement w-↑(age w)) := by
    rw [←Ruler.add,frame,forward,slide,frame]
    congr 1
    omega
  have h : Rightmost (frame (board w) 64) (board w) (pivot w-7) := by
    constructor
    · rw [f,e,show pivot w-7+displacement w-↑(age w)= -87 by unfold pivot;omega]
      exact z.1
    intro i hi
    rw [f,e]
    exact z.2 _ (by unfold pivot at hi;omega)
  exact ((sender w).change 5).unique h

theorem visit (a : Bool) (v : Word) :
    (sender (a::v)).tap 5+↑(2*first a v:Nat)= -7 := by rw [pin,alignment];omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Seed.Space
