import Rule30.CompassQueueFlareRelaySource
import Rule30.CompassQueueFlareWidth

/-! A fixed raw header 55 and one spacer. The upper cut is tap eight.
The first three symbols suffice to compute its launch phase. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Relay
open Fast (Top Clock raw)
open Pulse (Word)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)

def wire (w : Word) := w.getLast?.toList ++ w.take 1 ++ w.getLast?.toList

theorem wired (m : Nat) (b : Bool) : wire (tape m b)=(after m b).take 3 := by
  rw [wire,tape,List.getLast?_append]
  cases b <;> rfl

theorem residue (w : Word) : launch 0 w%512=launch 0 (w.take 3) := by
  match w with
  | [] => rfl
  | [b] => cases b <;> rfl
  | [b,c] => cases b <;> cases c <;> rfl
  | b::c::d::v =>
    rw [formula,formula]
    simp [body]
    cases b <;> cases c <;> cases d <;> simp [Bool.toNat] <;> omega

def upper (w : Word) := Ray.walk (55<<<19) (4*launch 0 (w.take 3)+1)
def fuel (w : Word) := 2^18*upper w+0x1dab8
def board (n : Nat) (w : Word) := Rounds.install n (fuel w)

theorem cropped (w : Word) : upper w=Ray.walk (55<<<19) (4*(launch 0 w%512)+1) := by
  rw [residue];rfl

theorem ready (n : Nat) (w : Word) : Armed (board n w) (site n) := by
  apply Rounds.armed
  unfold fuel
  omega

theorem retained (n : Nat) (w : Word) : Top (board n w) (site n+18) (upper w) := by
  have h := (Rounds.initial n (fuel w)).higher 18
  rw [show fuel w>>>18=upper w by
    rw [fuel,Nat.shiftRight_eq_div_pow,Nat.mul_add_div (by decide)];omega] at h
  exact h

theorem payload (m : Nat) (b : Bool) :
    upper (after m b)=if b then 0x142e86e else 0x143b041 := by
  cases b with
  | false => rw [upper,show (after m false).take 3=[true,false,true] from rfl];decide +kernel
  | true => rw [upper,show (after m true).take 3=[false,true,false] from rfl];decide +kernel

private theorem checks (m : Nat) (b : Bool) :
    let u := upper (after m b)
    Ray.walk u 4>>>19=u>>>19 ∧
    Ray.walk u 1024=u ^^^ 1 ∧
    Ray.walk (u>>>9) 64=(u>>>9) ^^^ 1 ∧
    (List.ofFn fun i : Fin (raw program).length =>
      (Ray.walk u 3).testBit (19+1+i.val))=raw program ∧
    u<2^25 := by
  rw [payload]
  cases b <;> decide +kernel

theorem returned (n m : Nat) (b : Bool) :
    ∀ i≥site n+↑(37:Nat), frame (board n (after m b)) (2^2) i=board n (after m b) i := by
  rw [show site n+↑(37:Nat)=site n+18+↑(19:Nat) by omega]
  exact (retained n _).returns (checks m b).1

def clock (n m : Nat) (b : Bool) :=
  Rounds.clock n (fuel (after m b)) 2 37 (launch 0 (after m b)) (returned n m b)

set_option maxRecDepth 3000 in
theorem taps (n m : Nat) (b : Bool) :
    (clock n m b).tap 8=site n+18 ∧ (clock n m b).tap 4=site n+27 := by
  have h := retained n (after m b)
  refine ⟨(clock n m b).locate h 8 (checks m b).2.1,?_⟩
  rw [show site n+27=site n+18+↑(9:Nat) by omega]
  exact (clock n m b).locate (h.higher 9) 4 (checks m b).2.2.1

theorem loaded (n m : Nat) (b : Bool) : (clock n m b).Loaded program := by
  apply Eq.trans _ (checks m b).2.2.2.1
  unfold Clock.table
  congr 1
  funext i
  rw [←(retained n (after m b)).run 3 (19+1+i.val)]
  change frame _ 3 (site n+↑(37:Nat)+1+↑i.val)=_
  congr 1
  omega

theorem blank (n m : Nat) (b : Bool) (i : Int) (h : site n+43≤i) :
    board n (after m b) i=false := by
  obtain ⟨k,rfl⟩ : ∃ k : Nat,i=site n+18+↑k := ⟨(i-(site n+18)).toNat,by omega⟩
  rw [retained n _ k]
  have a := (checks m b).2.2.2.2
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a (Nat.pow_le_pow_right (by decide) (by omega)))

theorem empty (n : Nat) : ¬rings (board n []) :=
  Rounds.silent (ready n []) (Rounds.initial n _) (by decide +kernel)

theorem sheltered (n m : Nat) : ¬rings (board n (after m false)) := by
  apply Rounds.silent (ready n _) (Rounds.initial n _)
  rw [fuel,payload]
  decide +kernel

theorem sent (n m : Nat) : first (board n (after m true)) (205+26*n) := by
  rw [show 205+26*n=11*16+11+flightTime n by unfold flightTime;omega]
  apply Rounds.alarm (ready n _) (Rounds.initial n _)
  rw [fuel,payload]
  decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Relay
