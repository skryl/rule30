import Rule30.HiddenTileRestartInverse
import Rule30.Simulation

/-!
One 24-cell stationary interface. The two possible temporal borders
are allowed to differ. The compatibility checks in the subsequent
modules make their installed continuations identical.
-/
namespace Rule30.LampStop.Borrow.Toggle
open HiddenTile
open Restart (under ladder rewind)
open Ruler (frame)

structure Word where
  bits : Nat
  code : Nat
  deriving DecidableEq

def Word.clock (w : Word) (t : Nat) := (w.code >>> (2*t))%4

def plant (w : Word) (y : Row) : Row := fun i =>
  if i< -23 then under w.clock 1 24 y i else w.bits.testBit (i+23).toNat

def Fits (x y : Row) := ∀i,i≤0 → x i=y i

def canonical (p : Nat) := if p%2=1 then 3 else p%4
def Word.Valid (w : Word) := ∀x, Strip x (-23) 24 w.bits → ∀ t,t<24 →
  ∃q : Fin 4,Strip (frame x t) (-23) 2 q.val ∧ canonical q.val=w.clock t

variable {w : Word} {x y : Row}

theorem sites (h : Fits x (plant w y)) : Strip x (-23) 24 w.bits := by
  intro i l
  rw [h _ (by omega),plant,if_neg (by omega),show (-23+↑i+23:Int).toNat=i by omega]

private theorem effective (q : Fin 4) (z : Nat → Bool) (i : Nat) :
    ladder q.val z (i+1)=ladder (canonical q.val) z (i+1) := by
  induction i with
  | zero =>
    exact (by decide : ∀q : Fin 4, ∀b : Bool,
      Station.prepend (q.val.testBit 0,q.val.testBit 1) b =
      Station.prepend ((canonical q.val).testBit 0,(canonical q.val).testBit 1) b) q (z 0)
  | succ i ih => rw [ladder,ih];rfl

theorem step (h : Fits x (plant w y)) (v : w.Valid) : Fits (run x 24) y := by
  let z := fun r : Nat => y (-↑r)
  have trace (r u : Nat) (e : r+u=24) :
      ∀ i : Nat, frame x r (-23-↑i-1)=rewind w.clock r u z i := by
    induction r generalizing u with
    | zero =>
      intro i
      rw [Ruler.origin,h _ (by omega),plant,if_pos (by omega),under,show u=24 by omega,
        show (1-↑(24:Nat)-(-23-↑i-1)-1:Int).toNat=i by omega]
      have q : (fun r : Nat => y (1-↑r-1))=z := by
        funext m;unfold z;congr 1;omega
      rw [q]
    | succ r ih =>
      obtain ⟨q,b,c⟩ := v x (sites h) r (by omega)
      apply Restart.recover b (y:=rewind w.clock (r+1) u z)
      intro i
      rw [effective,c,ih (u+1) (by omega)]
      rfl
  intro i hi
  have a := trace 24 0 rfl (-i).toNat
  rw [frame,show -23-↑(-i).toNat-1+↑(24:Nat)=i by omega,rewind] at a
  dsimp only [z] at a
  rwa [show -↑(-i).toNat=i by omega] at a

end Rule30.LampStop.Borrow.Toggle
