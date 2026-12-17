import Rule30.BobbinCrossingClock

/-! Raw Rule 30 revisits both literal contacts and alternates the output every 4096 ticks. -/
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

def early (m : Nat) := 131174+8192*m
def beat (m : Nat) := early m+154

theorem half (n : Nat) (a b : Bool) (t : Nat) :
    Rightmost (frame (load n a b) (t+4096)) (frame (load n a b) t) pin := by
  have h := Ruler.front ((clock n a b).change 4) t
  rw [tapped] at h
  rw [Nat.add_comm,Ruler.add]
  exact h

theorem full (n : Nat) (a b : Bool) (t : Nat) (i : Int) (l : pin≤i) :
    frame (load n a b) (t+8192) i=frame (load n a b) t i := by
  have g := half n a b (t+4096)
  have h := half n a b t
  rw [show t+8192=t+4096+4096 by omega]
  by_cases e : pin=i
  · subst i
    rw [Bool.eq_not_of_ne g.1,Bool.eq_not_of_ne h.1,Bool.not_not]
  exact (g.2 _ (by omega)).trans (h.2 _ (by omega))

theorem lapsAt (n : Nat) (a b : Bool) (t m : Nat) (i : Int) (l : pin≤i) :
    frame (load n a b) (t+8192*m) i=frame (load n a b) t i := by
  induction m with
  | zero => rw [Nat.mul_zero,Nat.add_zero]
  | succ m ih => rw [Nat.mul_succ,←Nat.add_assoc,full _ _ _ _ _ l,ih]

theorem before (n : Nat) (a b : Bool) (m : Nat) :
    Top (frame (load n a b) (early m)) pin (bits a b) := by
  intro j
  rw [early,lapsAt _ _ _ _ _ _ (by omega),
    ←lapsAt n a b _ (laps n) _ (by omega),←opening,prepared]
  exact stageTop _ _ _

theorem contacts (n : Nat) (a b : Bool) (m : Nat) :
    let z := real n a b (early m)
    let j := site n (early m)
    z (j+4)=(!a) ∧ z (j+6)=b ∧
    real n a b (beat m) (site n (beat m))=(a && b) := by
  have h := before n a b m
  have f : Top (frame (load n a b) (beat m)) pin (result a b) := by
    rw [beat,Ruler.add]
    exact h.run _
  rw [←physical] at h f
  dsimp only
  rw [show site n (early m)+4=point n (early m) (pin+↑(4:Nat)) by unfold site point;omega,
    show site n (early m)+6=point n (early m) (pin+↑(6:Nat)) by unfold site point;omega]
  exact ⟨(h 4).trans (operands _ _).2.1,(h 6).trans (operands _ _).2.2.1,
    (f 0).trans (output _ _).1⟩

theorem pulse (n : Nat) (a b : Bool) (m : Nat) :
    real n a b (beat m+4096) (site n (beat m+4096))=(!(a && b)) := by
  have h := half n a b (beat m)
  rw [←physical,←physical] at h
  rw [←(contacts n a b m).2.2]
  exact Bool.eq_not_of_ne h.1

end Rule30.ForwardLoom.Bobbin.Fifo.Crossing
