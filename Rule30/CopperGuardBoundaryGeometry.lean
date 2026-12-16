import Rule30.CopperGuardBoundaryArrival

/-!
Use only the actual raw word and the equality reference. The two
lengths used in the signed displacement are evaluated separately.
An odd residual aligns the ray and one extra factor of the age
gives enough room for the earlier generated writes.
-/
namespace Rule30.Copper.GuardBoundary
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (elapsed Loaded Move parse)
open Queue.Flare.Focus (train)
open DoubleRelay.Bobbin
open GuardChime
open GuardPrompt (data records)
open GuardPier (Ready Flight)

open Track.Fixed (source)

def pitch (p : Program) (w : Word) (q : Nat) :=
  scale p*2^w.length*4096^q*8
def difference (s a b : Nat) : Int := ↑(s*(2*a^3):Nat)-↑(s*(2*b^3+1):Nat)

theorem negative (s : Nat) {a b : Nat} (d : a≤b) : difference s a b≤0 := by
  have h := Nat.pow_le_pow_left d 3
  have l := Nat.mul_le_mul_left s (by omega : 2*a^3≤2*b^3+1)
  unfold difference
  omega

theorem positive (s : Nat) {a b : Nat} (d : b<a) :
    ∃k,a^2≤2*k+1 ∧ difference s a b=↑(s*(2*k+1)) := by
  have f : b^3+a^2≤a^3 := by
    rw [Nat.pow_succ a 2,Nat.pow_succ b 2]
    apply Nat.le_trans _ (Nat.mul_le_mul_left (a^2) d)
    rw [show b.succ=b+1 by rfl,Nat.mul_succ]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      (Nat.le_of_lt d) 2)) _
  have g := Nat.pow_pos (n:=2) (by omega : 0<a)
  let k := a^3-b^3-1
  have e : 2*a^3=2*b^3+1+(2*k+1) := by unfold k;omega
  refine ⟨k,by unfold k;omega,?_⟩
  rw [difference,e,Nat.mul_add]
  omega

theorem tune (p : Program) (w : Word) (q : Nat) :
    pitch p w q=scale p*2^(w.length+(12*q+2)+1) := by
  rw [pitch,Nat.add_assoc w.length,Nat.add_assoc (12*q),Nat.pow_add 2 w.length,
    Nat.pow_add 2 (12*q),Nat.pow_mul 2 12 q,Nat.mul_assoc,Nat.mul_assoc]

variable (x y : Nat)

def position :=
  difference (pitch source (tape x y) (slot y)) (age 0 (tape x y)) (reference y)

theorem close (h : x≤y) : position x y≤0 :=
  negative _ (Nat.le_of_not_gt (mt (ordered compare 0 y y x).mp (Nat.not_lt.mpr h)))

theorem openPort (h : y<x) :
    ∃k, GuardPier.square (tape x y)≤2*k+1 ∧
      position x y=↑(GuardPier.post source (command x y) k) := by
  have l : reference y<age 0 (tape x y) := (ordered compare 0 y y x).mpr h
  obtain ⟨k,b,g⟩ := positive (pitch source (tape x y) (slot y)) l
  refine ⟨k,b,?_⟩
  rw [position,g,tune,GuardPier.post,command]

theorem room : GuardPier.span source+14≤GuardPier.rank (command x y) := by
  have a := GuardPier.size x y
  apply Nat.le_trans a
  unfold GuardPier.rank GuardPier.command GuardPier.index command
  have l := fromReference y
  cases GuardPier.lead (tape x y) <;> simp [Bool.toNat] <;> omega

theorem arrival (h : y<x) :
    ∃d,Flight source (tape x y) (position x y) (command x y) d := by
  obtain ⟨k,b,g⟩ := openPort x y h
  rw [g]
  exact GuardPier.launch source _ _ k (room x y) (GuardPier.before _ _ (hit x y h).1 b)

end Rule30.Copper.GuardBoundary
